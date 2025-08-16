data Bool where 
 True :: Bool 
 False :: Bool 

data Int where 



class Eq a
class D  a  

instance Eq Int => Eq Bool 

data List a where 
  Nil  :: forall b c. Eq a, b ~ c => List a 
  Cons :: forall b c. D a, a ~ b, Eq c => a -> List a -> List a


class Refl a b 

data T a where 
 MkT :: T a 

-- instance Refl Int Int 


f = MkT



nil = Cons True Nil
-- nil  :: forall a. List a 
cons :: forall a. a -> List a -> List a 


glue :: forall d a b. (D a, a ~ b, D (T Int)) => Int -> d 

single :: forall a. a -> List a 

idsinst :: (forall a. a -> a) -> (forall a. a -> a)

data T a where 
 MkT :: T a

data Unit where 
 Unit :: Unit 


op x = case x of 
          True -> False 
          False -> True 

idno2 z = z 


inc :: Int -> Int 
id  :: forall a. a -> a 
ids :: List (forall a b. Refl a b => a -> a) 
idls :: List (forall a. List a -> List a) 
all :: forall a b. a -> b 

choose4 :: forall a b. a -> a -> b -> List a -> Int 


bot :: forall a. a 

choose :: forall a. a -> a -> Bool 

seq :: forall a b. a -> b -> Int 

choose11 :: forall a. (forall c. c -> a) -> (forall d. d -> a) -> List a -> Int 




