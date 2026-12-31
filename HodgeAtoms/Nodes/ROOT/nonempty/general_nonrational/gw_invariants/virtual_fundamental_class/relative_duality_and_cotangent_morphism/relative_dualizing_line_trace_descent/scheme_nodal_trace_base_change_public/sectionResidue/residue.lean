module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

/-- A frame of the nodal line on an affine open `j` of the smooth locus sends the differential `dt`
to `1`. -/
def IsNodalFrameOfDifferential {C S : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f]
    {B : CommRingCat.{u}} (j : Spec B ⟶ f.smoothLocus.toScheme) [IsOpenImmersion j]
    (ℓ : (pullback (j ≫ f.smoothLocus.ι)).obj ω[f] ≅ tilde (ModuleCat.of B B)) (t : B) : Prop :=
  IsFrameOfSection j ((pullbackComp j f.smoothLocus.ι).app ω[f] ≪≫ ℓ)
    ((schemeNodalDualizingLine_smoothLocusIso (𝟙 _) f f (Category.comp_id f)).inv.val.app
      (op (j ''ᵁ ⊤)) (affineChartDifferential (f.smoothLocus.ι ≫ f) j t))

/-- A map from the direct image of the structure sheaf along a section `s` to the nodal line in
degree `-1` is the residue class of `s`: for every local equation `t` of the section on an affine
open of the smooth locus it is the Koszul class of `t` in the frame `dt`. -/
def IsSectionResidue {R : Type u} [CommRing R] {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R))
    [PrestableFamily f] (s : Spec (CommRingCat.of R) ⟶ C)
    (ρ : R[s].obj (derivedStructureSheaf _) ⟶ (D[C, -1]).obj ω[f]) : Prop :=
  ∀ (B : CommRingCat.{u}) (t : B) (j : Spec B ⟶ f.smoothLocus.toScheme) [IsOpenImmersion j]
    (k : Spec (CommRingCat.of (B ⧸ Ideal.span (Set.range (dotProductEquiv B (Fin 1) fun _ => t)))) ⟶
      Spec (CommRingCat.of R))
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv B (Fin 1) fun _ => t)))))) s (j ≫ f.smoothLocus.ι))
    (ℓ : (pullback (j ≫ f.smoothLocus.ι)).obj ω[f] ≅ tilde (ModuleCat.of B B)),
    t ∈ nonZeroDivisors B → IsNodalFrameOfDifferential f j ℓ t →
    IsKoszulTraceDegreeZero s _ ω[f] (c := 1) (by norm_num) ρ (fun _ => t) (j ≫ f.smoothLocus.ι) k sq
      (structureSheafFrame k) ℓ

/-- The defining property of the residue class of a section. -/
theorem isSectionResidue_iff {R : Type u} [CommRing R] {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R))
    [PrestableFamily f] (s : Spec (CommRingCat.of R) ⟶ C)
    (ρ : R[s].obj (derivedStructureSheaf _) ⟶ (D[C, -1]).obj ω[f]) :
    IsSectionResidue f s ρ ↔
    ∀ (B : CommRingCat.{u}) (t : B) (j : Spec B ⟶ f.smoothLocus.toScheme) [IsOpenImmersion j]
      (k : Spec (CommRingCat.of (B ⧸ Ideal.span (Set.range (dotProductEquiv B (Fin 1) fun _ => t)))) ⟶
        Spec (CommRingCat.of R))
      (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv B (Fin 1) fun _ => t)))))) s (j ≫ f.smoothLocus.ι))
      (ℓ : (pullback (j ≫ f.smoothLocus.ι)).obj ω[f] ≅ tilde (ModuleCat.of B B)),
      t ∈ nonZeroDivisors B → IsNodalFrameOfDifferential f j ℓ t →
      IsKoszulTraceDegreeZero s _ ω[f] (c := 1) (by norm_num) ρ (fun _ => t) (j ≫ f.smoothLocus.ι) k sq
        (structureSheafFrame k) ℓ :=
  (Iff.rfl)

/-- The defining property of a frame of the nodal line that sends `dt` to `1`. -/
theorem isNodalFrameOfDifferential_iff {C S : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f]
    {B : CommRingCat.{u}} (j : Spec B ⟶ f.smoothLocus.toScheme) [IsOpenImmersion j]
    (ℓ : (pullback (j ≫ f.smoothLocus.ι)).obj ω[f] ≅ tilde (ModuleCat.of B B)) (t : B) :
    IsNodalFrameOfDifferential f j ℓ t ↔
      IsFrameOfSection j ((pullbackComp j f.smoothLocus.ι).app ω[f] ≪≫ ℓ)
        ((schemeNodalDualizingLine_smoothLocusIso (𝟙 _) f f (Category.comp_id f)).inv.val.app
          (op (j ''ᵁ ⊤)) (affineChartDifferential (f.smoothLocus.ι ≫ f) j t)) :=
  (Iff.rfl)

end HodgeAtoms
