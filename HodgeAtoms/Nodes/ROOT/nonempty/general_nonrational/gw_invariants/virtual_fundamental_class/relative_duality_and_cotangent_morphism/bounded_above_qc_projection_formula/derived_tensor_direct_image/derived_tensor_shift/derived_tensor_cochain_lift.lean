module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_tensor_bifunctor
public import Mathlib.Algebra.Homology.BifunctorShift

public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] HasDerivedCategory.standard

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

namespace HodgeAtoms

/-- On flat-term K-flat cochain complexes, the derived tensor bifunctor of the localized
complexes is isomorphic, naturally in both variables, to the localization of their total
tensor complex. -/
theorem derivedTensorBifunctor_cochainLift :
    let A := SheafOfModules (ringCatSheaf R)
    letI (K G : CochainComplex A ℤ) : HasTensor K G :=
      HomologicalComplex.instHasTensorOfHasTensorX K G
    let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
    let Pc : ObjectProperty (CochainComplex A ℤ) :=
      fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)
    let Lc : Pc.FullSubcategory ⥤ DerivedCategory A := Pc.ι ⋙ q ⋙ DerivedCategory.Qh
    Nonempty ((((Functor.whiskeringLeft₂ (DerivedCategory A)).obj Lc).obj Lc).obj
        (derivedTensorBifunctor R) ≅
      (Pc.ι ⋙ ((curriedTensor A).map₂CochainComplex ⋙
        (Functor.whiskeringRight _ _ _).obj (q ⋙ DerivedCategory.Qh))) ⋙
          (Functor.whiskeringLeft _ _ _).obj Pc.ι) := by
  intro A q Pc Lc
  unfold derivedTensorBifunctor
  extract_lets T S q' inner outer TH P W L F
  have : L.IsLocalization W := (FlatKResolution.subcategory_localization R).2.2
  let up : Pc.FullSubcategory ⥤ P.FullSubcategory :=
    P.lift (Pc.ι ⋙ q) (fun X => X.property)
  have general : ∀ hF : MorphismProperty.IsInvertedBy₂ W W F,
      Nonempty ((((Functor.whiskeringLeft₂ (DerivedCategory A)).obj Lc).obj Lc).obj
          (Localization.lift₂ F hF L L) ≅
        (Pc.ι ⋙ (T ⋙ (Functor.whiskeringRight _ _ _).obj (q ⋙ DerivedCategory.Qh))) ⋙
          (Functor.whiskeringLeft _ _ _).obj Pc.ι) := by
    intro hF
    let i := Localization.Lifting₂.iso L L W W F (Localization.lift₂ F hF L L)
    let k (X Y : Pc.FullSubcategory) :
        DerivedCategory.Q.obj ((T.obj X.obj).obj Y.obj) ⟶
          DerivedCategory.Qh.obj (q.obj ((T.obj X.obj).obj Y.obj)) :=
      (DerivedCategory.quotientCompQhIso A).inv.app ((T.obj X.obj).obj Y.obj)
    refine ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y =>
      (i.app (up.obj X)).app (up.obj Y) ≪≫
        (DerivedCategory.quotientCompQhIso A).symm.app ((T.obj X.obj).obj Y.obj)) ?_) ?_⟩
    · intro Y Y' g
      have h₁ : ((Localization.lift₂ F hF L L).obj (Lc.obj X)).map (Lc.map g) ≫
          (i.hom.app (up.obj X)).app (up.obj Y') =
          (i.hom.app (up.obj X)).app (up.obj Y) ≫
            DerivedCategory.Q.map ((T.obj X.obj).map g.hom) :=
        (i.hom.app (up.obj X)).naturality (up.map g)
      have h₂ : DerivedCategory.Q.map ((T.obj X.obj).map g.hom) ≫ k X Y' =
          k X Y ≫ DerivedCategory.Qh.map (q.map ((T.obj X.obj).map g.hom)) :=
        DerivedCategory.quotientCompQhIso_inv_naturality _
      change ((Localization.lift₂ F hF L L).obj (Lc.obj X)).map (Lc.map g) ≫
          (i.hom.app (up.obj X)).app (up.obj Y') ≫ k X Y' =
        ((i.hom.app (up.obj X)).app (up.obj Y) ≫ k X Y) ≫
          DerivedCategory.Qh.map (q.map ((T.obj X.obj).map g.hom))
      rw [reassoc_of% h₁, h₂, Category.assoc]
    · intro X X' f
      ext Y
      have h₁ : ((Localization.lift₂ F hF L L).map (Lc.map f)).app (Lc.obj Y) ≫
          (i.hom.app (up.obj X')).app (up.obj Y) =
          (i.hom.app (up.obj X)).app (up.obj Y) ≫
            DerivedCategory.Q.map ((T.map f.hom).app Y.obj) :=
        congr_app (i.hom.naturality (up.map f)) (up.obj Y)
      have h₂ : DerivedCategory.Q.map ((T.map f.hom).app Y.obj) ≫ k X' Y =
          k X Y ≫ DerivedCategory.Qh.map (q.map ((T.map f.hom).app Y.obj)) :=
        DerivedCategory.quotientCompQhIso_inv_naturality _
      change ((Localization.lift₂ F hF L L).map (Lc.map f)).app (Lc.obj Y) ≫
          (i.hom.app (up.obj X')).app (up.obj Y) ≫ k X' Y =
        ((i.hom.app (up.obj X)).app (up.obj Y) ≫ k X Y) ≫
          DerivedCategory.Qh.map (q.map ((T.map f.hom).app Y.obj))
      rw [reassoc_of% h₁, h₂, Category.assoc]
  exact general _

end HodgeAtoms
