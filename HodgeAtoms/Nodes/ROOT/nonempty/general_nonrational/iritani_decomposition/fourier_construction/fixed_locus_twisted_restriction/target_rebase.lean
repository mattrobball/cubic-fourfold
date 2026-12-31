module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_action_cell

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {S : Scheme.{0}}
local notation "X" => (schemeStack S)

/-- When two group actions give the same target translation and the same
coefficient there, their induced coefficients agree on every test map. -/
theorem bigJFixed_target_rebase {T T' U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hT : IsDeligneMumford T)
    (hT' : IsDeligneMumford T') (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom T X) (p' a' : StackInGroupoids.Hom T' X)
    (w : StackInGroupoids.Hom X T) (w' : StackInGroupoids.Hom X T')
    (r : StackInGroupoids.Hom X X)
    (hp : Cell(X,X;w.vcomp p,Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor X)))
    (ha : Cell(X,X;w.vcomp a,r))
    (hp' : Cell(X,X;w'.vcomp p',Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor X)))
    (ha' : Cell(X,X;w'.vcomp a',r))
    (K : D[X]) (α : (dmStackDerivedPullback a hX hT).obj K ⟶ (dmStackDerivedPullback p hX hT).obj K)
    (α' : (dmStackDerivedPullback a' hX hT').obj K ⟶ (dmStackDerivedPullback p' hX hT').obj K)
    (b : (dmStackDerivedPullback r hX hX).obj K ⟶
      (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor X)) hX hX).obj K)
    (hb : bigJFixed_target_coefficient hX hT hX p a w hp ha K α b)
    (hb' : bigJFixed_target_coefficient hX hT' hX p' a' w' hp' ha' K α' b)
    (F G : StackInGroupoids.Hom U X) (i : StackInGroupoids.Hom U T)
    (e : Cell(U,T;i,F.vcomp w)) (u : Cell(U,X;i.vcomp p,F)) (v : Cell(U,X;i.vcomp a,G))
    (χ : (dmStackDerivedPullback G hX hU).obj K ⟶ (dmStackDerivedPullback F hX hU).obj K)
    (hχ : bigJFixed_target_coefficient hX hT hU p a i u v K α χ) :
    ∃ (u' : Cell(U,X;(F.vcomp w').vcomp p',F)) (v' : Cell(U,X;(F.vcomp w').vcomp a',G)),
      bigJFixed_target_coefficient hX hT' hU p' a' (F.vcomp w') u' v' K α' χ := by
  let l := Bicategory.rightUnitor (B := SchPseudofunctor.{0}) F
  obtain ⟨c,hc⟩ := bigJFixed_target_action_cell hX hT hX p a w hp ha K α b hb
    hU F i e u v χ hχ l
  let u' := Bicategory.associator (B := SchPseudofunctor.{0}) F w' p' ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) F hp' ≪≫ l
  let v' := Bicategory.associator (B := SchPseudofunctor.{0}) F w' a' ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) F ha' ≪≫ c
  refine ⟨u',v',?_⟩
  let χ' := (dmEtaleDerivedTriangleComparison a' (F.vcomp w') G v' hT' hX hU).inv.app K ≫
    (dmStackDerivedPullback (F.vcomp w') hT' hU).map α' ≫
    (dmEtaleDerivedTriangleComparison p' (F.vcomp w') F u' hT' hX hU).hom.app K
  have h' : bigJFixed_target_coefficient hX hT' hU p' a' (F.vcomp w') u' v' K α' χ' :=
    (bigJFixed_target_coefficient_iff ..).mpr rfl
  have hc' := bigJFixed_target_restrict hX hT' hX p' a' w' hp' ha' K α' b hb'
    hU F (F.vcomp w') (Iso.refl _) u' v' χ' h' l c
  rw [hc.trans hc'.symm]
  exact h'

end HodgeAtoms.Stack
