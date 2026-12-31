module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.weightSplit.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "χ[" b "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))

/-- If a closed immersion of smooth projective complex varieties is fixed by the rank-one torus,
has finite locally free conormal sheaf whose inverse equivariant comparison acts by multiplication
by the character `-b`, and its dual conormal sheaf is isomorphic to `V b`, then `{b}` with `V` is
the normal weight decomposition of the immersion. -/
theorem isNormalWeightDecomposition_of_scalar
    (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (i : F.over ⟶ Y.over) (b : ℤ)
    (V : ({b} : Finset ℤ) → FiniteLocallyFreeSheaf F.scheme) :
    letI : ModObj (T).X (Over.mk F.over.hom) := ModObj.trivialAction (T).X (Over.mk F.over.hom)
    letI : ModObj (T).X (Over.mk Y.over.hom) := inferInstanceAs (ModObj (T).X Y.over)
    letI : Flat (T).X.hom := by
      rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
      exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
    let i' : Over.mk F.over.hom ⟶ Over.mk Y.over.hom := i
    ∀ [IsClosedImmersion i'.left] [IsModHom (T).X i']
      (hC : Scheme.Modules.isFiniteLocallyFree F.over.left (Scheme.Hom.conormal i'.left).obj),
      (equivariantConormalPullbackIso (G := (T).X) i').inv =
        Scheme.Modules.globalSectionsSmul _ ((fst (T).X (Over.mk F.over.hom)).left.appTop χ[-b]) →
      Nonempty ((V ⟨b, Finset.mem_singleton_self b⟩).obj ≅
        (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i'.left).obj, hC⟩).obj) →
      IsNormalWeightDecomposition Y F i {b} V := by
  let : ModObj (T).X (Over.mk F.over.hom) := ModObj.trivialAction (T).X (Over.mk F.over.hom)
  let : ModObj (T).X (Over.mk Y.over.hom) := inferInstanceAs (ModObj (T).X Y.over)
  let : Flat (T).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  let : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
  intro i' hcl hmod hC hw hiso
  unfold IsNormalWeightDecomposition
  let N := FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i'.left).obj, hC⟩
  let L := equivariantNormalLinearization (G := (T).X) i' hC
  let D := CharacterWeightDecomposition.ofLinearization F.over.hom N.obj L rfl
  have hl := equivariantNormalLinearization_scalar (G := (T).X) i' hC
    ((fst (T).X (Over.mk F.over.hom)).left.appTop χ[-b]) hw
  have hs := characterWeightSummand_of_scalar F.over.hom N.obj (-b) L D (by
    rw [← appTop_eqToHom_transport]
    exact hl)
  refine ⟨hcl, hmod, hC, ?_, ?_⟩
  · intro c hc
    have hne : -c ≠ -b := by
      intro heq
      exact hc (Finset.mem_singleton.mpr (neg_inj.mp heq))
    exact hs.1 (-c) hne
  · intro α
    have hα : α = ⟨b, Finset.mem_singleton_self b⟩ :=
      Subtype.ext (Finset.mem_singleton.mp α.2)
    subst hα
    obtain ⟨eV⟩ := hiso
    obtain ⟨eD⟩ := hs.2
    exact ⟨eV.trans eD.symm⟩

end HodgeAtoms
