module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_section
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.LocallyQuasiIso
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row

public noncomputable section
open CategoryTheory Opposite AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w
variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})
  (M N : SimplicialObject (PresheafOfModulesOfCommRing.{w} R.obj))

/-- On a section in degree zero the cochain homotopy obtained by sheafifying
a simplicial homotopy is the negative of its unique degree-zero operator. -/
theorem exists_towerCochainHomotopy_section
    {f g : M ⟶ N} (H : SimplicialObject.Homotopy f g) :
    ∃ h : Homotopy ((towerCochainFunctor R).map f) ((towerCochainFunctor R).map g),
      towerCochainSection R M 0 ≫ (h.hom 0 (-1)).val =
        (-H.h (0 : Fin 1)) ≫ towerCochainSection R N 1 := by
  let F := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
  let K := (alternatingFaceMapComplex _).obj (M ⋙ F)
  let L := (alternatingFaceMapComplex _).obj (N ⋙ F)
  let e := ComplexShape.embeddingDownNat
  have h₀ : e.f 0 = 0 := rfl
  have h₁ : e.f 1 = -1 := rfl
  let b := -H.h (0 : Fin 1)
  let t := (H.whiskerRight F).toChainHomotopy
  have : F.Additive := Stacks.PresheafOfModules.additive_sheafification _
  have ht : t.hom 0 1 = F.map b := by
    change SimplicialObject.Homotopy.ToChainHomotopy.hom (H.whiskerRight F) 0 (0 + 1) = _
    rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
    simp [b, SimplicialObject.Homotopy.whiskerRight]
  have he : (K.extendXIso e h₀).inv ≫ (t.extend e).hom 0 (-1) =
      F.map b ≫ (L.extendXIso e h₁).inv := by
    rw [t.extend_hom_eq e h₀ h₁]
    change (K.extendXIso e h₀).inv ≫ (K.extendXIso e h₀).hom ≫ t.hom 0 1 ≫ (L.extendXIso e h₁).inv = _
    rw [Iso.inv_hom_id_assoc, ht]
  refine ⟨t.extend e, ?_⟩
  rw [towerCochainSection_eq, towerCochainSection_eq]
  exact (congrArg (fun q => η.app (M.obj (op (SimplexCategory.mk 0))) ≫ q.val) he).trans
    (congrArg (fun q => q ≫ (L.extendXIso e h₁).inv.val) (η.naturality b).symm)

/-- An additive test of the first homotopy operator which is a difference
of endpoint values on each elementary homotopy has the same formula on any
chain of homotopies. -/
theorem exists_towerCochainHomotopy_of_potential
    {V : Type*} [Category* V] {X Y : SimplicialObject V}
    (F : V ⥤ PresheafOfModulesOfCommRing.{w} R.obj)
    {A : Type*} [AddCommGroup A]
    (P : (X ⟶ Y) → A)
    (v : ((((towerCochainFunctor R).obj (X ⋙ F)).X 0) ⟶
      (((towerCochainFunctor R).obj (Y ⋙ F)).X (-1))) →+ A)
    (h : ∀ {f g : X ⟶ Y} (H : SimplicialObject.Homotopy f g)
      (z : ((towerCochainFunctor R).obj (X ⋙ F)).X 0 ⟶ ((towerCochainFunctor R).obj (Y ⋙ F)).X (-1)),
      towerCochainSection R (X ⋙ F) 0 ≫ z.val =
        (-F.map (H.h (0 : Fin 1))) ≫ towerCochainSection R (Y ⋙ F) 1 →
      v z = P f - P g)
    (f g : X ⟶ Y)
    (hp : Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g) :
    ∃ t : Homotopy ((towerCochainFunctor R).map (Functor.whiskerRight f F))
        ((towerCochainFunctor R).map (Functor.whiskerRight g F)),
      v (t.hom 0 (-1)) = P f - P g := by
  induction hp with
  | rel f g hfg =>
    obtain ⟨H⟩ := hfg
    obtain ⟨t, ht⟩ := exists_towerCochainHomotopy_section R _ _ (H.whiskerRight F)
    exact ⟨t, h H _ ht⟩
  | refl f => exact ⟨Homotopy.refl _, by simp⟩
  | symm f g _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t.symm, by change v (-t.hom 0 (-1)) = _; rw [map_neg, ht, neg_sub]⟩
  | trans f g k _ _ ih ij =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := ij
    exact ⟨t.trans s, by change v (t.hom 0 (-1) + s.hom 0 (-1)) = _; rw [map_add, ht, hs]; abel⟩

end HodgeAtoms.Stack
