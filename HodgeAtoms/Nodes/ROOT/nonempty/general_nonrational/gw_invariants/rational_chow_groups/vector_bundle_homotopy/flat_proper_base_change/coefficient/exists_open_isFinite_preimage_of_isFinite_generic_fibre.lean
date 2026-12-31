module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.isFinite_restrict_of_locallyQuasiFinite_of_genericFiber_finite
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.isFinite_restrict_of_le_finite_neighborhood

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A locally finite type, separated morphism to an integral scheme that is flat over some
open neighbourhood of the generic point and has finite generic fibre is finite over the whole
preimage of some open neighbourhood of the generic point. Step of
`isSeparatedHom_after_shrink_of_finite_generic_scheme_rep`. -/
@[blueprint "exists_open_isFinite_preimage_of_isFinite_generic_fibre"]
theorem exists_open_isFinite_preimage_of_isFinite_genericFiber {X U : Scheme.{u}}
    [IsIntegral U] (f : X ⟶ U) [LocallyOfFiniteType f] [IsSeparated f]
    (hflat : ∃ W : U.Opens, genericPoint U ∈ W ∧ Flat (f ∣_ W))
    (hgf : IsFinite (pullback.snd f (U.fromSpecResidueField (genericPoint U)))) :
    ∃ V : U.Opens, genericPoint U ∈ V ∧
      IsFinite (f.resLE V (f ⁻¹ᵁ V) le_rfl) ∧
      IsPullback (f ⁻¹ᵁ V).ι (f.resLE V (f ⁻¹ᵁ V) le_rfl) f V.ι := by
  have hhom : ∀ {Z : Scheme.{u}} {A B : Z.Opens} (h : A ≤ B) (z : A.toScheme),
      ((Z.homOfLE h) z).1 = z.1 := fun h z => Scheme.homOfLE_apply h z
  have hres : ∀ {Z Y : Scheme.{u}} (g : Z ⟶ Y) {A : Y.Opens} {B : Z.Opens} (h : B ≤ g ⁻¹ᵁ A)
      (z : B.toScheme), ((g.resLE A B h) z).1 = g.base z.1 := by
    intro _ _ g _ _ h z
    exact Scheme.Hom.coe_resLE_apply g h z
  obtain ⟨V₀, hV₀, Wx, hpts, hWx, hfinWx⟩ :=
    exists_finite_neighborhood_of_genericFiber_finite f hgf
  obtain ⟨W, hηW, hflatW⟩ := hflat
  set V : U.Opens := V₀ ⊓ W
  have hηV : genericPoint U ∈ V := ⟨hV₀, hηW⟩
  set Wx' : X.Opens := Wx ⊓ f ⁻¹ᵁ V
  have hWx'le : Wx' ≤ f ⁻¹ᵁ V := inf_le_right
  have hfinWx' : IsFinite (f.resLE V Wx' hWx'le) := by
    have hpb : IsPullback (f.resLE V Wx' hWx'le) (X.homOfLE inf_le_left)
        (U.homOfLE inf_le_left) (f.resLE V₀ Wx hWx) := by
      refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
      · apply (cancel_mono V₀.ι).mp
        simp
      · ext y
        constructor
        · rintro ⟨u, hu⟩
          have hu' : u.1 = f.base y.1 :=
            (hhom inf_le_left u).symm.trans ((congrArg Subtype.val hu).trans (hres f hWx y))
          have hfyV : f.base y.1 ∈ V := hu' ▸ u.2
          refine ⟨⟨y.1, y.2, hfyV⟩, Subtype.ext ?_⟩
          exact hhom inf_le_left ⟨y.1, y.2, hfyV⟩
        · rintro ⟨z, hz⟩
          have hz' : z.1 = y.1 := (hhom inf_le_left z).symm.trans (congrArg Subtype.val hz)
          refine ⟨⟨f.base z.1, z.2.2⟩, Subtype.ext ?_⟩
          exact (hhom inf_le_left _).trans ((congrArg f.base hz').trans (hres f hWx y).symm)
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hfinWx
  have hsub : f ⁻¹ᵁ V ≤ Wx := by
    intro x hxV
    have hxW : x ∈ f ⁻¹ᵁ W := f.preimage_mono inf_le_right hxV
    set xW : (f ⁻¹ᵁ W).toScheme := ⟨x, hxW⟩
    set ηW : W.toScheme := ⟨genericPoint U, hηW⟩
    have hηspec : ηW ⤳ (f ∣_ W) xW := by
      exact (subtype_specializes_iff (⟨genericPoint U, hηW⟩ : W) ((f ∣_ W) xW)).mpr
        ((genericPoint_spec U).specializes (Set.mem_univ _))
    obtain ⟨y', hy'x, hy'η⟩ := (Flat.generalizingMap (f ∣_ W)) hηspec
    have hyη : f.base y'.1 = genericPoint U := by
      have h := congrArg Subtype.val hy'η
      simpa [ηW] using h
    have hyWx : y'.1 ∈ Wx := hpts y'.1 hyη
    have hyV : y'.1 ∈ f ⁻¹ᵁ V := by
      change f.base y'.1 ∈ V
      rw [hyη]
      exact hηV
    have hyxV : (⟨y'.1, hyV⟩ : (f ⁻¹ᵁ V).toScheme) ⤳ ⟨x, hxV⟩ := by
      rw [subtype_specializes_iff]
      exact (subtype_specializes_iff y' xW).mp hy'x
    have hcomp : X.homOfLE hWx'le ≫ (f ∣_ V) = f.resLE V Wx' hWx'le := by
      apply (cancel_mono V.ι).mp
      simp
    have : IsFinite (X.homOfLE hWx'le ≫ (f ∣_ V)) := hcomp ▸ hfinWx'
    have : IsFinite (X.homOfLE hWx'le) := IsFinite.of_comp (X.homOfLE hWx'le) (f ∣_ V)
    have hclosed : IsClosed (Set.range (X.homOfLE hWx'le).base) :=
      (X.homOfLE hWx'le).isClosedMap.isClosed_range
    have hy_mem : (⟨y'.1, hyV⟩ : (f ⁻¹ᵁ V).toScheme) ∈ Set.range (X.homOfLE hWx'le).base :=
      ⟨⟨y'.1, hyWx, hyV⟩, Subtype.ext (hhom hWx'le ⟨y'.1, hyWx, hyV⟩)⟩
    obtain ⟨z, hz⟩ :=
      closure_minimal (Set.singleton_subset_iff.mpr hy_mem) hclosed
        (specializes_iff_mem_closure.mp hyxV)
    have hzx : z.1 = x := (hhom hWx'le z).symm.trans (congrArg Subtype.val hz)
    exact hzx ▸ z.2.1
  have hfinV : IsFinite (f ∣_ V) :=
    isFinite_restrict_of_le_finite_neighborhood f inf_le_left hWx hfinWx hsub
  refine ⟨V, hηV, ?_, ?_⟩
  · rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact hfinV
  · rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact (isPullback_morphismRestrict f V).flip

end HodgeAtoms.Stack
