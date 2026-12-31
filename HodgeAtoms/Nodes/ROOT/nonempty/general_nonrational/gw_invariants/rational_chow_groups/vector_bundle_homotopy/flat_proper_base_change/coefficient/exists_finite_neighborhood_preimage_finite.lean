module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.Topology.Spectral.ProConstructible
import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.OneStep.Shrinking
import StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeApproximation.Induction

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.Stack

universe u

/-- Shrinking to the entire inverse image: given a quasi-compact, locally
finite type, quasi-separated morphism `f : P ⟶ U` to an integral scheme, an
open `V` of `U` containing the generic point, and an open `W` of `P` inside
`f ⁻¹ᵁ V` containing every point over the generic point of `U` with
`f.resLE V W` finite, there is a smaller open `V'` of `U`, still
containing the generic point, whose entire inverse image `f ⁻¹ᵁ V'`
is finite over `V'` and is the pullback of `f` along `V'.ι`. Step of
`finiteNeighborhoodSchemePackaging`: shrink `V` away from the closure
of the image of the closed complement of `W`. Quasi-compactness is
essential here: without it the image of the closed complement need not
be constructible and its closure can contain the generic point (infinitely
many components over the closed points of `Spec Q[t]`), so no shrinking
works. With `f` quasi-compact, restricting to an affine neighbourhood of
the generic point makes `f` of finite type, the image of the closed
complement is constructible and does not contain the generic point (the
fibre over it lies in `W`), hence its closure does not either; shrink
`V` away from that closure, then restrict the finite morphism. -/
@[blueprint "exists_finite_neighborhood_preimage_finite"]
theorem exists_finite_neighborhood_preimage_finite {P U : Scheme.{u}} [AlgebraicGeometry.IsIntegral U]
    (f : P ⟶ U) [LocallyOfFiniteType f] [QuasiSeparated f] [QuasiCompact f]
    {V : U.Opens} (hVη : (genericPoint U : U) ∈ V)
    {W : P.Opens} (hWpts : ∀ x : P, f.base x = genericPoint U → x ∈ W)
    (hWV : W ≤ f ⁻¹ᵁ V) (hfin : IsFinite (f.resLE V W hWV)) :
    ∃ V' : U.Opens, V' ≤ V ∧ (genericPoint U : U) ∈ V' ∧
      IsFinite (f.resLE V' (f ⁻¹ᵁ V') le_rfl) ∧
      IsPullback (f ⁻¹ᵁ V').ι (f.resLE V' (f ⁻¹ᵁ V') le_rfl) f V'.ι := by
  -- An affine open neighbourhood `U0` of the generic point inside `V`.
  obtain ⟨U0, hU0aff, hηU0, hU0V⟩ :
      ∃ W0 : U.Opens, IsAffineOpen W0 ∧ (genericPoint U : U) ∈ W0 ∧ W0 ≤ V := by
    obtain ⟨-, ⟨W0, hW0, rfl⟩, hxW0, hW0V⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open hVη V.is_open'
    exact ⟨W0, hW0, hxW0, hW0V⟩
  haveI : IsAffine U0.toScheme := hU0aff
  have hgenU : IsGenericPoint (genericPoint U : U) Set.univ :=
    isGenericPoint_def.mpr (genericPoint_closure U)
  have hgen0 : IsGenericPoint (⟨(genericPoint U : U), hηU0⟩ : U0.toScheme) Set.univ := by
    rw [isGenericPoint_def]
    apply Set.eq_univ_of_forall
    intro y
    have hspec : (⟨(genericPoint U : U), hηU0⟩ : U0.toScheme) ⤳ y :=
      (subtype_specializes_iff _ _).mpr (specializes_iff_mem_closure.mpr
        (by rw [genericPoint_closure]; exact Set.mem_univ _))
    exact specializes_iff_mem_closure.mp hspec
  -- Affine opens in `P` covering the preimage of `U0`, chosen per point.
  have hex : ∀ x : P, x ∈ f ⁻¹ᵁ U0 → ∃ A : P.Opens, IsAffineOpen A ∧ x ∈ A ∧ A ≤ f ⁻¹ᵁ U0 := by
    intro x hx
    obtain ⟨-, ⟨A, hA, rfl⟩, hxA, hAle⟩ :=
      P.isBasis_affineOpens.exists_subset_of_mem_open hx (f ⁻¹ᵁ U0).is_open'
    exact ⟨A, hA, hxA, hAle⟩
  choose A hAaff hxA hAle using hex
  have hcompact : IsCompact ((f ⁻¹ᵁ U0 : P.Opens) : Set P) := by
    have h := QuasiCompact.isCompact_preimage (f := f) (U0 : Set U) U0.is_open'
      hU0aff.isCompact
    simpa using h
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover
    (fun i : {x : P // x ∈ f ⁻¹ᵁ U0} => ((A i.1 i.2 : P.Opens) : Set P))
    (fun i => (A i.1 i.2).is_open')
    (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxA x hx⟩)
  -- The image in `U0` of the closed complement of `W`, piece by piece.
  have hpro : ∀ i : {x : P // x ∈ f ⁻¹ᵁ U0},
      TauCeti.IsProConstructible
        (⇑(f.resLE U0 (A i.1 i.2) (hAle i.1 i.2)) '' (⇑(A i.1 i.2).ι ⁻¹' (W : Set P)ᶜ)) := by
    intro i
    haveI : IsAffine (A i.1 i.2).toScheme := hAaff i.1 i.2
    apply TauCeti.IsProConstructible.image
    · exact (isClosed_compl_iff.mpr W.is_open').preimage
        (Scheme.Hom.continuous _) |>.isProConstructible
    · exact Scheme.Hom.isSpectralMap _
  set S0 : Set U0.toScheme := ⋃ i ∈ t,
    ⇑(f.resLE U0 (A i.1 i.2) (hAle i.1 i.2)) '' (⇑(A i.1 i.2).ι ⁻¹' (W : Set P)ᶜ) with hS0
  have hS0pro : TauCeti.IsProConstructible S0 := by
    rw [TauCeti.isProConstructible_iff_isClosed]
    exact @isClosed_biUnion_finset _ _ (constructibleTopology _) _ _
      (fun i _ => TauCeti.isProConstructible_iff_isClosed.mp (hpro i))
  have hηS : (⟨(genericPoint U : U), hηU0⟩ : U0.toScheme) ∉ S0 := by
    intro hmem
    rw [hS0] at hmem
    obtain ⟨i, -, x, hxsi, hxi⟩ := Set.mem_iUnion₂.mp hmem
    have hcoe := Scheme.Hom.coe_resLE_apply f (hAle i.1 i.2) x
    rw [hxi] at hcoe
    exact hxsi (hWpts _ hcoe.symm)
  have hηclosure : (⟨(genericPoint U : U), hηU0⟩ : U0.toScheme) ∉ closure S0 := by
    intro hmem
    apply hηS
    apply TauCeti.IsProConstructible.mem_of_isGenericPoint hS0pro
    have hclosureη : closure {(⟨(genericPoint U : U), hηU0⟩ : U0.toScheme)} = Set.univ :=
      isGenericPoint_def.mp hgen0
    have huniv : closure S0 = Set.univ :=
      Set.eq_univ_of_forall (fun y => closure_minimal (Set.singleton_subset_iff.mpr hmem)
        isClosed_closure (hclosureη.symm ▸ Set.mem_univ y))
    exact isGenericPoint_def.mpr (hclosureη.trans huniv.symm)
  -- The shrunk open: `U0` minus the closure of the image of the complement.
  set V' : U.Opens := ⟨(U0 : Set U) \ closure (Subtype.val '' S0),
    U0.is_open'.sdiff isClosed_closure⟩ with hV'def
  have hηV' : (genericPoint U : U) ∈ V' := by
    refine ⟨hηU0, fun hmem => hηclosure ?_⟩
    have hcl : closure S0 = Subtype.val ⁻¹' closure (Subtype.val '' S0) :=
      Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image S0
    rw [hcl]
    exact hmem
  have hpreW : f ⁻¹ᵁ V' ≤ W := by
    intro x hx
    by_contra hxW
    have hxU0 : x ∈ f ⁻¹ᵁ U0 := hx.1
    obtain ⟨i, hit, hxiA⟩ : ∃ i ∈ t, x ∈ ((A i.1 i.2 : P.Opens) : Set P) := by
      have hcov := ht hxU0
      simpa only [Set.mem_iUnion, exists_prop] using hcov
    apply hx.2
    apply subset_closure
    refine ⟨f.resLE U0 (A i.1 i.2) (hAle i.1 i.2) ⟨x, hxiA⟩, ?_, ?_⟩
    · rw [hS0]
      exact Set.mem_iUnion₂.mpr ⟨i, hit, ⟨x, hxiA⟩, hxW, rfl⟩
    · exact Scheme.Hom.coe_resLE_apply f (hAle i.1 i.2) ⟨x, hxiA⟩
  have hV'le : V' ≤ V := Set.sdiff_subset.trans hU0V
  refine ⟨V', hV'le, hηV', ?_, Stacks.AlgebraicGeometry.isPullback_ι_resLE f V' (f ⁻¹ᵁ V') rfl⟩
  -- Restrict the finite morphism `f.resLE V W` to `V'` and conjugate by the
  -- identifications of the restricted opens.
  set PW := W.ι ⁻¹ᵁ (f ⁻¹ᵁ V') with hPWdef
  set PV := V.ι ⁻¹ᵁ V' with hPVdef
  have hPW : PW = (f.resLE V W hWV) ⁻¹ᵁ PV := by
    ext y
    simp [hPWdef, hPVdef]
    rw [show V.ι ((f.resLE V W hWV) y) = f (W.ι y) from
      Scheme.Hom.coe_resLE_apply f hWV y]
  have hg'fin : IsFinite ((f.resLE V W hWV).resLE PV PW hPW.le) := by
    have hpb := Stacks.AlgebraicGeometry.isPullback_ι_resLE (f.resLE V W hWV) PV PW hPW
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hfin
  have hm_eq : f.resLE V' (f ⁻¹ᵁ V') le_rfl =
      ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage W) hpreW).hom ≫ (f.resLE V W hWV).resLE PV PW hPW.le ≫
        ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V) hV'le).inv := by
    have hα : ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage W) hpreW).hom ≫ PW.ι = P.homOfLE hpreW := by
      show ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage W) hpreW).hom ≫ (W.ι ⁻¹ᵁ (f ⁻¹ᵁ V')).ι = P.homOfLE hpreW
      exact Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage_hom_ι W hpreW
    have hα2 : (((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage W) hpreW).hom ≫ PW.ι) ≫ W.ι = (f ⁻¹ᵁ V').ι := by
      rw [hα]
      simp
    have hβ : ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V) hV'le).inv ≫ V'.ι = PV.ι ≫ V.ι := by
      have h1 : ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V) hV'le).hom ≫ PV.ι = U.homOfLE hV'le := by
        show ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V) hV'le).hom ≫ (V.ι ⁻¹ᵁ V').ι = U.homOfLE hV'le
        exact Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage_hom_ι V hV'le
      have h2 : ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V) hV'le).hom ≫ PV.ι ≫ V.ι = V'.ι := by
        rw [← Category.assoc, h1]
        simp
      apply (cancel_epi ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V) hV'le).hom).mp
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      exact h2.symm
    apply (cancel_mono V'.ι).mp
    simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, hβ]
    rw [← Category.assoc _ PV.ι V.ι,
      Scheme.Hom.resLE_comp_ι,
      Category.assoc PW.ι _ V.ι,
      Scheme.Hom.resLE_comp_ι,
      ← Category.assoc ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage W) hpreW).hom PW.ι (W.ι ≫ f),
      ← Category.assoc (((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage W) hpreW).hom ≫ PW.ι) W.ι f,
      hα2]
  rw [hm_eq]
  haveI := hg'fin
  haveI := ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage W) hpreW).isIso_hom
  haveI := ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V) hV'le).isIso_inv
  infer_instance

end HodgeAtoms.Stack
