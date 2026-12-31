module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.prism_potential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
public noncomputable section
open CategoryTheory Opposite AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w
variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
open PresheafCotangent CocycleSections

/-- The image of a degree-one generator under a lift into the polynomial
resolution has potential equal to the difference of its two face potentials. -/
theorem cotangentStage_cocycle {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    (S : SimplicialObject (Over (Under.mk (Sheaf.homEquiv φ)))) :
    let T := presheafCotangentAugmentedStages (Sheaf.homEquiv φ)
    let F := augmentedDifferentials (Sheaf.homEquiv φ)
    let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap φ)
    let L := cotangentCochainComplexOfSheafMap φ
    let e := (K.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
    let γ := e ≫ L.pOpcycles (-1)
    let n := op (SimplexCategory.mk 0)
    let m := op (SimplexCategory.mk 1)
    ∀ (c : S ⟶ T) (V : C) (x : (S.obj m).left.right.obj (op V)),
      let z (i : Fin 2) := (c.app n).left.right.app (op V)
        ((S.map (SimplexCategory.δ i).op).left.right.app (op V) x)
      (L.pOpcycles (-1)).val.app (op V)
        ((((towerCochainFunctor B).map (Functor.whiskerRight c F)).f (-1)).val.app (op V)
          ((towerCochainSection B (S ⋙ F) 1).app (op V) (generator (S.obj m) (op V) x))) =
        cocycleValue γ V (MvPolynomial.X (z 0)) - cocycleValue γ V (MvPolynomial.X (z 1)) := by
  intro T F K L e γ n m c V x z
  have hγ : K.d 2 1 ≫ γ = 0 := by
    have h := (K.extend ComplexShape.embeddingDownNat).d_pOpcycles (-2) (-1)
    have h₂ : ComplexShape.embeddingDownNat.f 2 = -2 := rfl
    have h₁ : ComplexShape.embeddingDownNat.f 1 = -1 := rfl
    rw [K.extend_d_eq ComplexShape.embeddingDownNat h₂ h₁, Category.assoc, Category.assoc] at h
    apply (cancel_epi (K.extendXIso ComplexShape.embeddingDownNat h₂).hom).mp
    rw [Limits.comp_zero]
    exact h
  let y := (c.app m).left.right.app (op V) x
  have hz (i : Fin 2) : (T.map (SimplexCategory.δ i).op).left.right.app (op V) y = z i :=
    congrArg (fun k : S.obj m ⟶ T.obj n => k.left.right.app (op V) x)
      (c.naturality (SimplexCategory.δ i).op).symm
  let w := Functor.whiskerRight c F
  let u := generator (S.obj m) (op V) x
  have he : (((towerCochainFunctor B).map w).f (-1)).val.app (op V)
      ((towerCochainSection B (S ⋙ F) 1).app (op V) u) =
      e.val.app (op V) (cotangentSheafGenerator φ 1 V y) := by
    refine (congrArg (fun k => k.app (op V) u)
      (towerCochainSection_map B (S ⋙ F) (T ⋙ F) w 1)).trans ?_
    refine (congrArg ((towerCochainSection B (T ⋙ F) 1).app (op V))
      (augmentedModuleMap_generator (c.app m) (op V) x)).trans ?_
    rw [towerCochainSection_eq]
    exact congrArg (e.val.app (op V)) (cotangentSheafGenerator_eq φ 1 V y).symm
  refine (congrArg ((L.pOpcycles (-1)).val.app (op V)) he).trans ?_
  refine (cocycleValue_eq γ V y).symm.trans ?_
  rw [cocycleValue_boundary γ hγ V y]
  dsimp only [T] at hz
  rw [hz, hz]

/-- For a relation on which the second lift agrees, the cochain homotopy
has the same value modulo boundaries as any lifted pair with equal second faces. -/
theorem towerPrism_correction {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    (X S : SimplicialObject (Over (Under.mk (Sheaf.homEquiv φ)))) :
    let T := presheafCotangentAugmentedStages (Sheaf.homEquiv φ)
    let F := augmentedDifferentials (Sheaf.homEquiv φ)
    let L := cotangentCochainComplexOfSheafMap φ
    let n := op (SimplexCategory.mk 0)
    let m := op (SimplexCategory.mk 1)
    ∀ (l : X ⟶ S) (c : S ⟶ T) (g : X ⟶ T),
    Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) (l ≫ c) g →
    ∃ t : Homotopy ((towerCochainFunctor B).map (Functor.whiskerRight (l ≫ c) F))
        ((towerCochainFunctor B).map (Functor.whiskerRight g F)),
    ∀ (V : C) (x y : (X.obj n).left.right.obj (op V))
      (u v : (S.obj m).left.right.obj (op V)),
      let d (i : Fin 2) := (S.map (SimplexCategory.δ i).op).left.right.app (op V)
      let p := (l.app n).left.right.app (op V)
      let q := (g.app n).left.right.app (op V)
      let a := generator (X.obj n) (op V)
      let b := generator (S.obj m) (op V)
      d 0 u = p x → d 0 v = p y → d 1 u = d 1 v → q x = q y →
      (L.pOpcycles (-1)).val.app (op V)
        ((t.hom 0 (-1)).val.app (op V)
          ((towerCochainSection B (X ⋙ F) 0).app (op V) (a x - a y))) =
      (L.pOpcycles (-1)).val.app (op V)
        ((((towerCochainFunctor B).map (Functor.whiskerRight c F)).f (-1)).val.app (op V)
          ((towerCochainSection B (S ⋙ F) 1).app (op V) (b u - b v))) := by
  intro T F L n m l c g hp
  obtain ⟨t, ht⟩ := exists_cotangentHomotopy_generator φ X (l ≫ c) g hp
  refine ⟨t, ?_⟩
  intro V x y u v d p q a b hu hv hd hq
  let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap φ)
  let e := (K.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
  let P (z : (T.obj n).left.right.obj (op V)) :=
    cocycleValue (e ≫ L.pOpcycles (-1)) V (MvPolynomial.X z)
  let r := (c.app n).left.right.app (op V)
  let w := (towerCochainFunctor B).map (Functor.whiskerRight c F)
  let H := (L.pOpcycles (-1)).val.app (op V)
  let D := (t.hom 0 (-1)).val.app (op V)
  let E := (w.f (-1)).val.app (op V)
  let U := (towerCochainSection B (X ⋙ F) 0).app (op V)
  let W := (towerCochainSection B (S ⋙ F) 1).app (op V)
  have h (z : (X.obj n).left.right.obj (op V)) :
      H (D (U (a z))) = P (r (p z)) - P (q z) := ht V z
  have k (z : (S.obj m).left.right.obj (op V)) :
      H (E (W (b z))) = P (r (d 0 z)) - P (r (d 1 z)) := cotangentStage_cocycle φ S c V z
  let HD := H.hom.toAddMonoidHom.comp (D.hom.toAddMonoidHom.comp U.hom.toAddMonoidHom)
  let HE := H.hom.toAddMonoidHom.comp (E.hom.toAddMonoidHom.comp W.hom.toAddMonoidHom)
  refine (map_sub HD (a x) (a y)).trans (Eq.trans ?_ (map_sub HE (b u) (b v)).symm)
  refine (congrArg₂ (· - ·) (h x) (h y)).trans (Eq.trans ?_
    (congrArg₂ (· - ·) (k u) (k v)).symm)
  rw [hu, hv, hd, hq, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

end HodgeAtoms.Stack
