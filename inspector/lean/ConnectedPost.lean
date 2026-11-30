import QueryPost
import ConnectedOffer

namespace AzizMackenzie.QueryPost

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
generalize_query_rule AzizMackenzie.ConnectedCuts.present_ok
#print axioms Rules.AzizMackenzie.ConnectedCuts.present_ok

end AzizMackenzie.QueryPost

