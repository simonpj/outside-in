data Int where 

data Bool where 
 True  :: Bool 
 False :: Bool 


data List a where 
  Nil :: forall a. List a 
  Cons :: forall a. a -> List a -> List a 

type family F a
type family G b 

type instance F a = G (List a)



f :: forall a. F a -> Int 
-- f x = x 

g :: forall b. F b 


test = f g  


type instance G (List a) = Int 
test' = f g 
