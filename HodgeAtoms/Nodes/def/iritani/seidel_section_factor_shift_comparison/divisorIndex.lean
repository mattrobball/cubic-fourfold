module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_index
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_index.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.weightSplit.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.componentValues
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "χ[" b "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))

/-- Pulling a global function along the equality isomorphism is transport
in the family of global sections. -/
theorem appTop_eqToHom_transport {X Y : Scheme.{0}} (e : X = Y) (x : Γ(Y, ⊤)) :
    (eqToHom e).appTop x = (e.symm ▸ x : Γ(X, ⊤)) := by
  subst e
  simp

/-- For an immersion with scalar inverse conormal comparison, the
section index uses a family concentrated in the opposite character. -/
theorem seidelSectionIndex_pure
    (F Y : Over S) [AlgebraicGeometry.IsIntegral F.left] [Smooth F.hom]
    [IsProjective F.hom] [ModObj T Y]
    (i : F ⟶ Y)
    (h : letI : ModObj T F := ModObj.trivialAction T F
      ∃ hcl : IsClosedImmersion i.left,
        IsModHom T i ∧
          (letI := hcl
           Scheme.Modules.isFiniteLocallyFree F.left (Scheme.Hom.conormal i.left).obj))
    (b : ℤ)
    (hw : letI : ModObj T F := ModObj.trivialAction T F
          letI : IsClosedImmersion i.left := h.choose
          letI : IsModHom T i := h.choose_spec.1
          ∀ [Flat (T).hom], (equivariantConormalPullbackIso (G := T) i).inv =
            Scheme.Modules.globalSectionsSmul _ ((fst T F).left.appTop χ[b])) :
    letI : IsClosedImmersion i.left := h.choose
    let A : SmoothProjectiveComplexVariety := { scheme := F.left, structureMap := F.hom }
    ∃ V : ℤ → FiniteLocallyFreeSheaf F.left,
      seidelSectionInverseEuler F Y i h = seidelWeightSplitInverseEulerIndex A V ∧
      (∀ α : ℤ, -α ≠ b → IsZero (V α).obj) ∧
      ∀ α : ℤ, -α = b → Nonempty ((V α).obj ≅ SheafOfModules.dual i.left.conormal.obj) := by
  let : ModObj T F := ModObj.trivialAction T F
  let : IsClosedImmersion i.left := h.choose
  let : IsModHom T i := h.choose_spec.1
  let : ModObj T (Over.mk F.hom) := ModObj.trivialAction T (Over.mk F.hom)
  let : ModObj T (Over.mk Y.hom) := (inferInstance : ModObj T Y)
  let : IsLocallyNoetherian F.left := LocallyOfFiniteType.isLocallyNoetherian F.hom
  let : Flat (T).hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  let N := FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, h.choose_spec.2⟩
  let L := equivariantNormalLinearization (G := T) i h.choose_spec.2
  let D := CharacterWeightDecomposition.ofLinearization F.hom N.obj L rfl
  let V (α : ℤ) : FiniteLocallyFreeSheaf F.left :=
    ⟨(D.summand (-α)).toSheafOfModules,
      characterWeightSummand_locallyFree F.hom N.obj N.property L rfl D (-α)⟩
  have hl := equivariantNormalLinearization_scalar (G := T) i h.choose_spec.2
    ((fst T F).left.appTop χ[b]) hw
  have hs := characterWeightSummand_of_scalar F.hom N.obj b L D (by
    rw [← appTop_eqToHom_transport]
    exact hl)
  refine ⟨V, seidelSectionInverseEuler_def F Y i h, fun α ha => hs.1 _ ha, ?_⟩
  intro α ha
  change Nonempty ((D.summand (-α)).toSheafOfModules ≅ N.obj)
  rw [ha]
  exact hs.2

end HodgeAtoms
