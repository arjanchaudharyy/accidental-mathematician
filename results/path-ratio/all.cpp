#include <bits/stdc++.h>
using namespace std;
int main() {
  for (int n = 3; n <= 7; n++) {
    int cnt = 0, U = (1 << n) - 1;
    for (int mask = 0; mask < 1 << (n * (n - 1) / 2); mask++) {
      int adj[7] = {}, b = 0;
      for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++)
          if (mask >> b++ & 1)
            adj[i] |= 1 << j, adj[j] |= 1 << i;
      int seen = 1;
      for (int q = 1; q;) {
        int i = __builtin_ctz(q);
        q = (q & (q - 1)) | (adj[i] & ~seen);
        seen |= adj[i];
      }
      if (seen != U)
        continue;
      cnt++;
      int lo[128] = {}, hi[128] = {}, cut[128] = {};
      for (int s = 1; s <= U; s++) {
        int v = __builtin_ctz(s), p = s & (s - 1);
        cut[s] = cut[p] + __builtin_popcount(adj[v]) -
                 2 * __builtin_popcount(adj[v] & p);
        lo[s] = 10000;
        for (int t = s; t; t &= t - 1) {
          int a = s ^ (t & -t);
          lo[s] = min(lo[s], lo[a] + cut[s]);
          hi[s] = max(hi[s], hi[a] + cut[s]);
        }
      }
      int L = 0, h = -1;
      for (int v = 0; v < n; v++) {
        int d = __builtin_popcount(adj[v]);
        L += d == 1;
        if (d == 3)
          h = v;
      }
      bool tree = __builtin_popcount(mask) == n - 1;
      int delta = (n * n / 2 - 1) * lo[U] - hi[U] * (n - 1);
      assert(delta >= 0 && (delta == 0) == (tree && L == 2));
      if (delta == 0 || n < 5)
        continue;
      bool ok = false;
      if (tree && L == 3) {
        vector<int> arms;
        for (int t = adj[h]; t; t &= t - 1) {
          int w = __builtin_ctz(t), d = 1, p = h;
          while (adj[w] != (1 << p)) {
            int x = __builtin_ctz(adj[w] ^ (1 << p));
            p = w;
            w = x;
            d++;
          }
          arms.push_back(d);
        }
        sort(arms.begin(), arms.end());
        ok = arms[0] == 1 && (n % 2 || !(arms[1] % 2));
      }
      delta = (n * (n + 1) / 2 - 3) * lo[U] - hi[U] * n;
      assert(delta >= 0 && (delta == 0) == ok);
    }
    cout << n << " " << cnt << endl;
  }
}
