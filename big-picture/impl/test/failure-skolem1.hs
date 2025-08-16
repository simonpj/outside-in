class Eq a 

type family F a 

--class Eq a where 

data Int where 

data List a where 
  Nil :: forall a. List a 
  Cons :: forall a. a -> List a -> List a 

data Bool where 
  True :: Bool 
  False :: Bool 


-- An existential type 
data T where 
  MkT :: forall b. b -> T 

eq :: forall a b. b -> b

-- Should fail but works! 
f z x = case x of 
          MkT y -> eq y






