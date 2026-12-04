from probe import OUT,out
import hashlib,json
def main():
    tags=["global488","c3w","c3w243","c3w240c"]
    records={}
    for tag in tags:
        p=OUT/(tag+"_receipt.json")
        if not p.exists():continue
        r=json.loads(p.read_bytes());d=OUT/(tag+"_dual.json")
        sha=hashlib.sha256(d.read_bytes()).hexdigest();assert sha==r["dual_sha256"]
        records[tag]={"threshold":r["threshold"],"density":r["density"],"cut_floor":r["minimum_cut_cost"],
                      "sha256_dual":sha,"sha256_receipt":hashlib.sha256(p.read_bytes()).hexdigest(),
                      "maximum":r["maximum"],"nonnegative":r["nonnegative"],"types":r["induced_types"]}
    out("receipt_index.json",records);print("receipts",len(records))
if __name__=="__main__":main()

