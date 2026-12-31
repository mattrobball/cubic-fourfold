module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.TorusAction.Action
import TauCeti.Geometry.Toric.Algebraic.Fan.TorusAction.Naturality

/-!
# The toric morphism of a subdivision of fans is equivariant

A subdivision `Φ` of a fan `Ψ` has the same lattice, so the toric schemes of `Φ` and `Ψ` have the
same dense torus. The toric morphism between them is equivariant for this torus and is the identity
on it.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti.Toric
open scoped MonObj

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {N M : Type} [AddCommGroup N] [AddCommGroup M] [Module ℝ M] {i : N →+ M}
  (hi : IsIntegralLattice i)

/-- An affine toric map induced by identities is the identity. -/
private lemma affineToricSchemeMap_eq_id {f : N →+ N} {g : M →ₗ[ℝ] M} (hf : f = AddMonoidHom.id N)
    (hg : g = LinearMap.id) (hfg : ∀ n, g (i n) = i (f n)) {σ : PointedCone ℝ M}
    (hσ : Set.MapsTo g σ σ) : affineToricSchemeMap hi hi f g hfg hσ = 𝟙 _ := by
  subst hf hg
  exact affineToricSchemeMap_id hi σ

/-- The toric morphism of a subdivision is equivariant for the dense torus. -/
theorem isModHom_toFanHom {Φ Ψ : TauCeti.Toric.Fan i} (h : Φ.IsSubdivision Ψ) :
    letI : ModObj ((affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒)
      (Φ.algebraicRealization.asOver 𝐒) := Φ.algebraicRealizationModObj
    letI : ModObj ((affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒)
      (Ψ.algebraicRealization.asOver 𝐒) := Ψ.algebraicRealizationModObj
    IsModHom ((affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒)
      (h.toFanHom.algebraicMap.asOver 𝐒) := by
  let : ModObj ((affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒)
    (Φ.algebraicRealization.asOver 𝐒) := Φ.algebraicRealizationModObj
  let : ModObj ((affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒)
    (Ψ.algebraicRealization.asOver 𝐒) := Ψ.algebraicRealizationModObj
  have hmap : (((affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒) ◁
      (h.toFanHom.algebraicMap.asOver 𝐒)).left = h.toFanHom.algebraicActionMap := by
    have e1 := h.toFanHom.algebraicActionMap_comp_fst
    rw [affineToricSchemeMap_eq_id _ h.toFanHom_latticeMap h.toFanHom_realMap,
      Category.comp_id] at e1
    apply pullback.hom_ext
    · exact (Over.whiskerLeft_left_fst _).trans e1.symm
    · exact (Over.whiskerLeft_left_snd _).trans h.toFanHom.algebraicActionMap_comp_snd.symm
  have a1 : (γ[(affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒,
      Φ.algebraicRealization.asOver 𝐒]).left = Φ.algebraicRealizationAction :=
    (congrArg (fun f => f.left) Φ.algebraicRealizationModObj_smul).trans
      Φ.algebraicRealizationActionOver_left
  have a2 : (γ[(affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒,
      Ψ.algebraicRealization.asOver 𝐒]).left = Ψ.algebraicRealizationAction :=
    (congrArg (fun f => f.left) Ψ.algebraicRealizationModObj_smul).trans
      Ψ.algebraicRealizationActionOver_left
  constructor
  apply Over.OverMorphism.ext
  refine (congrArg (· ≫ h.toFanHom.algebraicMap) a1).trans
    (h.toFanHom.algebraicActionMap_comp_algebraicRealizationAction.symm.trans ?_)
  rw [← hmap, ← a2]
  rfl

/-- The toric morphism of a subdivision is the identity on the common dense torus. -/
theorem denseTorusι_comp_toFanHom {Φ Ψ : TauCeti.Toric.Fan i} (h : Φ.IsSubdivision Ψ)
    (hΦ : Nonempty Φ.cones) (hΨ : Nonempty Ψ.cones) :
    Φ.denseTorusι hΦ ≫ h.toFanHom.algebraicMap = Ψ.denseTorusι hΨ := by
  have e1 := h.toFanHom.denseTorusι_comp_algebraicMap hΦ
  rw [affineToricSchemeMap_eq_id _ h.toFanHom_latticeMap h.toFanHom_realMap] at e1
  exact e1.trans (Category.id_comp _)

end HodgeAtoms
