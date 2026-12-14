// candidate registry: each returns (V, W) from features f, params PR, s = sG
typedef pair<double,double> (*CandFn)(const Feat&);
static double sp(double x){ return pow(sG, x); }
// c0: V = s^{(S1 - 2 S2 + S3)/2}-type (K=3 analogue on sorted adjacent scores), W = s^{-m}
pair<double,double> c0(const Feat& f){ double V = sp((double)(f.srt[1]-f.srt[0])); double W = sp(-f.srt[0]); return {V,W}; }
CandFn getCand(const string& c){ if(c=="c0") return c0; fprintf(stderr,"unknown cand\n"); exit(1); }
