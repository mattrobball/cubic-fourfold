module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Category.Grp.Abelian
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.cohomology_long_exact_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- On a proper scheme of dimension at most one with vanishing first structure-sheaf
cohomology, finitely globally generated quasi-coherent modules have vanishing positive
cohomology. This also applies to pullbacks of such modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.genus_zero_globally_generated_acyclic"]
theorem genus_zero_globally_generated_acyclic
    {k : Type u} [Field k] {C : Scheme.{u}} (p : C ⟶ Spec (.of k)) [IsProper p]
    (hdim : topologicalKrullDim C ≤ 1)
    (hgenus : Subsingleton (Cohomology (X := C) (SheafOfModules.unit C.ringCatSheaf) 1)) :
    (∀ (G : C.Modules), G.IsQuasicoherent →
      (∃ s : SheafOfModules.GeneratingSections (R := C.ringCatSheaf) G, s.IsFiniteType) →
      ∀ i : ℕ, 1 ≤ i → Subsingleton (Cohomology G i)) ∧
    (∀ {Y : Scheme.{u}} (f : C ⟶ Y) (A : Y.Modules), A.IsQuasicoherent →
      (∃ s : SheafOfModules.GeneratingSections (R := Y.ringCatSheaf) A, s.IsFiniteType) →
      ∀ i : ℕ, 1 ≤ i → Subsingleton (Cohomology ((Scheme.Modules.pullback f).obj A) i)) := by
  classical
  have : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace C := (quasiCompact_iff_compactSpace p).mp inferInstance
  have : IsNoetherian C := ⟨⟩
  have : NoetherianSpace C := IsNoetherian.noetherianSpace
  have hvan : ∀ (G : C.Modules) (i : ℕ), 2 ≤ i → Subsingleton (Cohomology G i) := by
    intro G i hi
    have := noetherian_dim_one_cohomology_vanishes C hdim
      ((SheafOfModules.toSheaf C.ringCatSheaf).obj G) i hi
    exact this
  have h1gen : ∀ (G : C.Modules), G.IsQuasicoherent →
      (∃ s : SheafOfModules.GeneratingSections (R := C.ringCatSheaf) G, s.IsFiniteType) →
      Subsingleton (Cohomology G 1) := by
    intro G hG hGf
    obtain ⟨s, hs⟩ := hGf
    let _ : Finite s.I := hs.finite
    let g : (SheafOfModules.free s.I : C.Modules) ⟶ G := s.π
    let a : C.Modules := (kernel g : C.Modules)
    let b : C.Modules := (SheafOfModules.free s.I : C.Modules)
    let c : C.Modules := (G : C.Modules)
    let S : ShortComplex C.Modules :=
      { X₁ := a
        X₂ := b
        X₃ := c
        f := kernel.ι g
        g := g
        zero := kernel.condition g }
    have hmono : ∀ {A B : C.Modules} (φ : A ⟶ B), Mono (kernel.ι φ) := by
      intro A B φ
      exact inferInstanceAs (Mono (ShortComplex.kernelSequence φ).f)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel s.π)
        mono_f := hmono g
        epi_g := SheafOfModules.GeneratingSections.epi s }
    haveI : Fintype s.I := Fintype.ofFinite s.I
    haveI : C.Over (Spec (.of k)) := ⟨p⟩
    haveI : HasBiproduct (C := C.Modules)
        (fun _ : s.I => SheafOfModules.unit C.ringCatSheaf) :=
      HasBiproduct.of_hasCoproduct _
    haveI : Subsingleton (Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) := hgenus
    have hfreebip : Subsingleton
        (Cohomology (⨁ fun _ : s.I => SheafOfModules.unit C.ringCatSheaf) 1) :=
      (Equiv.subsingleton_congr
        (AlgebraicGeometry.Scheme.Modules.cohomologyBiproductLinearEquiv k
          (fun _ : s.I => SheafOfModules.unit C.ringCatSheaf) 1).toEquiv).mpr inferInstance
    have hfree : Subsingleton (Cohomology b 1) :=
      (AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_congr
        (TauCeti.SheafOfModules.biproductIsoFree (R := C.sheaf) s.I) 1).mp hfreebip
    haveI : Subsingleton (Cohomology S.X₂ 1) := hfree
    have hex := ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomology_long_exact_sequence
      S hS).2.1 1).2.1
    haveI : Subsingleton (Cohomology S.X₁ 2) := hvan a 2 le_rfl
    refine ⟨fun x y => ?_⟩
    have key : ∀ z : Cohomology S.X₃ 1, z = 0 := by
      intro z
      have hz : cohomologyδ hS 1 2 rfl z = 0 := Subsingleton.elim _ _
      obtain ⟨w, hw⟩ := (hex z).mp hz
      rw [← hw, Subsingleton.elim w 0, map_zero]
    exact (key x).trans (key y).symm
  have hmain : ∀ (G : C.Modules), G.IsQuasicoherent →
      (∃ s : SheafOfModules.GeneratingSections (R := C.ringCatSheaf) G, s.IsFiniteType) →
      ∀ i : ℕ, 1 ≤ i → Subsingleton (Cohomology G i) := by
    intro G hG hGf i hi
    have hi1 : i = 1 ∨ 2 ≤ i := by omega
    rcases hi1 with rfl | hi2
    · exact h1gen G hG hGf
    · exact hvan G i hi2
  refine ⟨hmain, ?_⟩
  intro Y f A hA hAf i hi
  obtain ⟨s, hs⟩ := hAf
  haveI : A.IsQuasicoherent := hA
  have hqc : ((Scheme.Modules.pullback f).obj A).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback f A
  let s' : SheafOfModules.GeneratingSections (R := C.ringCatSheaf)
      ((Scheme.Modules.pullback f).obj A) :=
    @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ s
      (AlgebraicGeometry.Scheme.Modules.pullback f)
      (CategoryTheory.Adjunction.leftAdjoint_preservesColimits
        (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f))
      (AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso f).symm
  have hs' : s'.IsFiniteType := by
    refine ⟨?_⟩
    exact hs.finite
  exact hmain _ hqc ⟨s', hs'⟩ i hi

end HodgeAtoms
