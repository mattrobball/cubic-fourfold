module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.Fibers.Finite
public import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.isFinite_restrict_of_locallyQuasiFinite_of_genericFiber_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.exists_open_avoiding_quasiCompact_complement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.isFinite_restrict_of_le_finite_neighborhood

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.Stack

universe u

/-- Scheme-level packaging of finiteness near the generic point: a locally
finite type, quasi-separated morphism `f : P ⟶ U` to an integral scheme
with finite generic fibre, quasi-compact over some open neighbourhood `T`
of the generic point of `U` (the restriction `f ∣_ T` is quasi-compact),
and a point over the generic point of `U` is, after restricting to open
subschemes `U_W ⊆ P` and `U' ⊆ U`, finite and dominant, with `U'`
integral, `U_W` reduced when `P` is, the generic point of `U'` mapping
to the generic point of `U`, and `U_W` the entire inverse image of `U'`
in `P` (the square of the two inclusions and the restricted morphism
over `f` is a pullback square). The quasi-compactness over `T` is what
allows shrinking past the complement of the finite piece
(`exists_open_avoiding_quasiCompact_complement`,
`isFinite_restrict_of_le_finite_neighborhood`, as in Stacks Project
Lemma 29.52.1 (Tag 02NW) part (4)): without it the entire inverse image
of every generic neighbourhood can fail to be quasi-compact, hence not
finite. Packaged with `Scheme.Hom.resLE`,
`isIntegral_of_isOpenImmersion` and dominance from a point over the
generic point. Step of `genericFiberPullbackFiniteChart_exists`. -/
@[blueprint "finite_neighborhood_scheme_packaging"]
theorem finiteNeighborhoodSchemePackaging {P U : Scheme.{u}} [IsIntegral U] [IsReduced P]
    (f : P ⟶ U) [LocallyOfFiniteType f] [QuasiSeparated f]
    (hgf : IsFinite (Limits.pullback.snd f (U.fromSpecResidueField (genericPoint U))))
    (hqc : ∃ T : U.Opens, (genericPoint U : U) ∈ T ∧ QuasiCompact (f ∣_ T))
    (hne : ∃ x : P, f.base x = genericPoint U) :
    ∃ (U_W U' : Scheme.{u}) (_ : IsIntegral U') (h : U_W ⟶ U') (iW : U_W ⟶ P) (iU : U' ⟶ U),
      IsReduced U_W ∧ Nonempty U' ∧ IsFinite h ∧ IsDominant h ∧
      IsOpenImmersion iW ∧ IsOpenImmersion iU ∧ h ≫ iU = iW ≫ f ∧
      IsPullback iW h f iU ∧
      iU.base (genericPoint U') = genericPoint U := by
  obtain ⟨V₀, hV₀η, W, hWpts, hWV₀, hfinW⟩ :=
    exists_finite_neighborhood_of_genericFiber_finite f hgf
  obtain ⟨T, hTη, hTqc⟩ := hqc
  obtain ⟨V, _hVT, hVη, hsub⟩ :=
    exists_open_avoiding_quasiCompact_complement f hTη hTqc W hWpts
  -- Shrink to `V ⊓ V₀`, over which the entire preimage sits in the finite piece `W`.
  set V' : U.Opens := V ⊓ V₀ with hV'def
  have hηV' : (genericPoint U : U) ∈ V' := by
    simp [hV'def, hVη, hV₀η]
  have hsub' : f ⁻¹ᵁ V' ≤ W := by
    rw [hV'def, Scheme.Hom.preimage_inf]
    exact le_trans inf_le_left hsub
  have hfin' : IsFinite (f ∣_ V') :=
    isFinite_restrict_of_le_finite_neighborhood f inf_le_right hWV₀ hfinW hsub'
  have hfin : IsFinite (f.resLE V' (f ⁻¹ᵁ V') le_rfl) := by
    rwa [Scheme.Hom.resLE_eq_morphismRestrict]
  have hpb : IsPullback (f ⁻¹ᵁ V').ι (f.resLE V' (f ⁻¹ᵁ V') le_rfl) f V'.ι :=
    (Scheme.Hom.isPullback_resLE_of_eq f V' rfl).flip
  haveI : Nonempty V'.toScheme := ⟨⟨genericPoint U, hηV'⟩⟩
  have hintV : IsIntegral V'.toScheme := isIntegral_of_isOpenImmersion V'.ι
  haveI : IsIntegral V'.toScheme := hintV
  have hηV : IsGenericPoint (⟨genericPoint U, hηV'⟩ : V'.toScheme) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro y
    constructor
    · intro _
      exact Set.mem_univ y
    · intro _
      rw [specializes_iff_forall_open]
      intro O hO hyO
      have h1 : (genericPoint U : U) ⤳ y.val :=
        (genericPoint_spec U).specializes (Set.mem_univ _)
      set O' : V'.toScheme.Opens := ⟨O, hO⟩ with hO'def
      have hyO' : y.val ∈ V'.ι ''ᵁ O' := ⟨y, hyO, rfl⟩
      have h2 := h1.mem_open (V'.ι ''ᵁ O').isOpen hyO'
      obtain ⟨z, hzO, hz⟩ := h2
      have hzy : z = ⟨genericPoint U, hηV'⟩ := by
        apply Subtype.ext
        simp only [Scheme.Opens.ι_apply] at hz
        exact hz
      rw [← hzy]
      exact hzO
  have hgenV : genericPoint V'.toScheme = ⟨genericPoint U, hηV'⟩ :=
    (genericPoint_spec V'.toScheme).eq hηV
  obtain ⟨x, hx⟩ := hne
  have hxW : x ∈ f ⁻¹ᵁ V' := by
    rw [Scheme.Hom.mem_preimage, hx]
    exact hηV'
  have hy : (f.resLE V' (f ⁻¹ᵁ V') le_rfl).base
      (⟨x, hxW⟩ : (f ⁻¹ᵁ V').toScheme) = genericPoint V'.toScheme := by
    rw [hgenV]
    apply Subtype.ext
    show ((f.resLE V' (f ⁻¹ᵁ V') le_rfl) (⟨x, hxW⟩ : (f ⁻¹ᵁ V').toScheme)).val =
      genericPoint U
    rw [Scheme.Hom.coe_resLE_apply]
    exact hx
  have hdom : IsDominant (f.resLE V' (f ⁻¹ᵁ V') le_rfl) := by
    refine ⟨fun y => ?_⟩
    have hgenmem : genericPoint V'.toScheme ∈
        closure (Set.range ⇑(f.resLE V' (f ⁻¹ᵁ V') le_rfl)) :=
      subset_closure ⟨⟨x, hxW⟩, hy⟩
    have hycl : y ∈ closure ({genericPoint V'.toScheme} : Set V'.toScheme) :=
      specializes_iff_mem_closure.mp
        ((genericPoint_spec V'.toScheme).specializes (Set.mem_univ y))
    exact closure_minimal (Set.singleton_subset_iff.mpr hgenmem) isClosed_closure hycl
  refine ⟨(f ⁻¹ᵁ V').toScheme, V'.toScheme, hintV, f.resLE V' (f ⁻¹ᵁ V') le_rfl,
    (f ⁻¹ᵁ V').ι, V'.ι, inferInstance,
    inferInstance, hfin, hdom, inferInstance, inferInstance,
    f.resLE_comp_ι le_rfl, hpb, ?_⟩
  rw [hgenV]
  rfl

end HodgeAtoms.Stack
