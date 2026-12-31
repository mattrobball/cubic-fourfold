module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityFiber
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityAction
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityIndex
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.weightSplit.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- For the master degeneration of a smooth projective complex variety along a smooth integral
centre of codimension at least two, the infinity component `X ⟶ W` has normal weight
decomposition concentrated in weight `-1`, with weight-`-1` summand isomorphic to the trivial
rank-one free bundle `O_X`. -/
theorem masterFixedNormalX_weightDecomposition
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    letI : ModObj (T).X W.over := g.action
    let iX : X.over ⟶ W.over := g.infinityComponent
    let VX : ({-1} : Finset ℤ) → FiniteLocallyFreeSheaf X.scheme :=
      fun _ => FiniteLocallyFreeSheaf.free X.scheme PUnit
    IsNormalWeightDecomposition W X iX {-1} VX := by
  let W := masterEquivariantTarget X I
  let : ModObj (T).X W.over := g.action
  let : ModObj (T).X (Over.mk W.over.hom) := g.action
  let : ModObj (T).X (Over.mk X.over.hom) := ModObj.trivialAction (T).X (Over.mk X.over.hom)
  let : Flat (T).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  let : IsLocallyNoetherian X.over.left := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
  obtain ⟨hcl, hmod, hC⟩ := (seidelMasterFixedNormalData X.over I r hr hcodim g).1
  let i' : Over.mk X.over.hom ⟶ Over.mk W.over.hom := g.infinityComponent
  have : IsClosedImmersion i'.left := hcl
  have : IsModHom (T).X i' := hmod
  let ψ : Over.mk W.over.hom ⟶ Pline := masterBlowupBlowdown X.over I ≫ snd X.over Pline
  have hinv := infinityFiber_inverseConormal (D := Over.mk X.over.hom) (W := Over.mk W.over.hom)
    i' ψ (masterInfinityComponent_isPullback X.over I g) (masterProjection_scaling X.over I g)
  have hL := equivariantNormalLinearization_scalar (G := (T).X) i' hC _ hinv
  let E := (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i'.left).obj, hC⟩).obj
  let L := equivariantNormalLinearization (G := (T).X) i' hC
  let D := CharacterWeightDecomposition.ofLinearization X.over.hom E L rfl
  have hs := characterWeightSummand_of_scalar X.over.hom E 1 L D (by
    rw [← appTop_eqToHom_transport]
    exact hL)
  obtain ⟨eD⟩ := hs.2
  obtain ⟨eFree⟩ := masterInfinityNormalFree X.over I r hr hcodim g
  unfold IsNormalWeightDecomposition
  refine ⟨hcl, hmod, hC, ?_, ?_⟩
  · intro b hb
    exact hs.1 (-b) (fun hneg => hb (Finset.mem_singleton.mpr (by omega)))
  · intro α
    have hα : -α.1 = 1 := by
      have hmem : α.1 = -1 := Finset.mem_singleton.mp α.2
      omega
    change Nonempty ((FiniteLocallyFreeSheaf.free X.scheme PUnit).obj ≅
      (D.summand (-α.1)).toSheafOfModules)
    rw [hα, FiniteLocallyFreeSheaf.free_obj]
    exact ⟨eFree.symm ≪≫ eD.symm⟩

end HodgeAtoms
