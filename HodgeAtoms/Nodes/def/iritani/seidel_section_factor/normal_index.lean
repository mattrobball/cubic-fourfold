module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.weight_split_index
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.weight_summand_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The section factor of a fixed immersion, built from its dual conormal sheaf, the
linearization induced by the ambient torus action, its actual character weight decomposition,
and actual cohomology of the linearized O(-α). The linearization `a^* N ≅ q^* N` sends a normal
vector `v` to `t⁻¹ • v`, so the part of the normal bundle of weight `α` on normal vectors is the
summand of the character `-α`. -/
@[blueprint "seidel_section_inverse_euler"]
def seidelSectionInverseEuler
    (F Y : Over S) [AlgebraicGeometry.IsIntegral F.left] [Smooth F.hom]
    [IsProjective F.hom] [ModObj T Y]
    (i : F ⟶ Y)
    (h : letI : ModObj T F := ModObj.trivialAction T F
      ∃ hcl : IsClosedImmersion i.left,
        IsModHom T i ∧
          (letI := hcl
           Scheme.Modules.isFiniteLocallyFree F.left (Scheme.Hom.conormal i.left).obj)) :
    letI : MulAction ℂˣ (ComplexPoint F) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F))
    letI : ContinuousSMul ℂˣ (ComplexPoint F) :=
      trivialTorusAction_continuousSMul (ComplexPoint F)
    (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F) ℂ))ˣ := by
  letI : ModObj T F := ModObj.trivialAction T F
  letI : IsClosedImmersion i.left := h.choose
  letI : IsModHom T i := h.choose_spec.1
  letI : ModObj T (Over.mk F.hom) := ModObj.trivialAction T (Over.mk F.hom)
  letI : ModObj T (Over.mk Y.hom) := (inferInstance : ModObj T Y)
  letI : IsLocallyNoetherian F.left := LocallyOfFiniteType.isLocallyNoetherian F.hom
  letI : Flat (T).hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  let N := FiniteLocallyFreeSheaf.dual
    ⟨(Scheme.Hom.conormal i.left).obj, h.choose_spec.2⟩
  let L := equivariantNormalLinearization (G := T) i h.choose_spec.2
  let D := CharacterWeightDecomposition.ofLinearization F.hom N.obj L rfl
  let V (α : ℤ) : FiniteLocallyFreeSheaf F.left :=
    ⟨(D.summand (-α)).toSheafOfModules,
      characterWeightSummand_locallyFree F.hom N.obj N.property L rfl D (-α)⟩
  exact seidelWeightSplitInverseEulerIndex
    { scheme := F.left, structureMap := F.hom } V

end HodgeAtoms
