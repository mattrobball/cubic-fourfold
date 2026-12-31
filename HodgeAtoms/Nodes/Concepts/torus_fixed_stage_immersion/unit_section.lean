module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.aut_trivial_locus_isClosed
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- A split torus supplies a universal group label whose unit section detects equality
of morphisms of the Deligne–Mumford stack. -/
theorem splitTorus_faithful_unit_test (X : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    (hT : IsSplitTorusOver T) (U : Over S) :
    ∃ (W : Over S) (π : W ⟶ U) (e : U ⟶ W) (g : (yonedaGrp.obj T).obj (op W)),
      e ≫ π = 𝟙 U ∧ ((yonedaGrp.obj T).map e.op).hom g = 1 ∧
      (∀ (V : Over S) (f : V ⟶ U) (k : (yonedaGrp.obj T).obj (op V)),
        ∃ t : V ⟶ W, t ≫ π = f ∧ ((yonedaGrp.obj T).map t.op).hom g = k) ∧
      (X.val.map e.op.toLoc).toFunctor.Faithful := by
  let p := Limits.pullback.snd T.X.hom U.hom
  let W : Over S := Over.mk (p ≫ U.hom)
  let π : W ⟶ U := Over.homMk p rfl
  let g : W ⟶ T.X := Over.homMk (Limits.pullback.fst T.X.hom U.hom) Limits.pullback.condition
  let η : U.left ⟶ Limits.pullback T.X.hom U.hom :=
    Limits.pullback.lift (U.hom ≫ (MonObj.one (X := T.X)).left) (𝟙 U.left)
      (by simp [Category.assoc, Over.w])
  let e : U ⟶ W := Over.homMk η (by
    change η ≫ p ≫ U.hom = U.hom
    rw [← Category.assoc, show η ≫ p = 𝟙 U.left from Limits.pullback.lift_snd _ _ _, Category.id_comp])
  refine ⟨W, π, e, g, Over.OverMorphism.ext ?_, ?_, ?_, ?_⟩
  · exact Limits.pullback.lift_snd _ _ _
  · change e ≫ g = CartesianMonoidalCategory.toUnit U ≫ MonObj.one
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, Over.toUnit_left]
    exact Limits.pullback.lift_fst _ _ _
  · intro V f k
    let k' : V ⟶ T.X := k
    let t₀ := Limits.pullback.lift k'.left f.left ((Over.w k').trans (Over.w f).symm)
    have ht : t₀ ≫ p = f.left := Limits.pullback.lift_snd _ _ _
    let t : V ⟶ W := Over.homMk t₀ (by
      change t₀ ≫ p ≫ U.hom = V.hom
      rw [← Category.assoc, ht, Over.w])
    refine ⟨t, Over.OverMorphism.ext ht, ?_⟩
    change t ≫ g = k'
    exact Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _)
  · have : IsGroupoid (X.val.obj ⟨op W⟩) := X.property.1 _
    constructor
    intro x y f g' h
    let γ := f ≫ inv g'
    obtain ⟨O, hc, hO⟩ := sliceAut_trivialLocus_isClosed_of_sepDiag X hDM hSep W γ
    have hu : Set.range η ⊆ (O : Set W.left) := by
      apply (hO U e).mp
      dsimp only [γ]
      rw [Functor.map_comp, h, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    have ht := splitTorusOver_clopen_of_unit hT U O hc hu
    have hid := (hO W (𝟙 W)).mpr (by rw [ht]; exact Set.subset_univ _)
    let α : (X.val.map (𝟙 W).op.toLoc).toFunctor ≅ 𝟭 (X.val.obj ⟨op W⟩) :=
      Cat.Hom.toNatIso (X.val.mapId ⟨op W⟩)
    have hγ : γ = 𝟙 x := by
      have hn := α.hom.naturality γ
      change (X.val.map (𝟙 W).op.toLoc).toFunctor.map γ ≫ α.hom.app x = α.hom.app x ≫ γ at hn
      rw [hid, Category.id_comp] at hn
      exact (cancel_epi (α.hom.app x)).mp (hn.symm.trans (Category.comp_id _).symm)
    exact (cancel_mono (inv g')).mp (hγ.trans (IsIso.hom_inv_id g').symm)

end HodgeAtoms
