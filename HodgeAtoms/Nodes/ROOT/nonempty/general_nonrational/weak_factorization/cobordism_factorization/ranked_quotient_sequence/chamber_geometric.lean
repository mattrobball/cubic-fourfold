module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.no_limit_geometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.open_preimage_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.chamber_quotient_map.api
import TauCeti.AlgebraicGeometry.RelativeProj.Proper

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- A good quotient of an invariant open of `X`, restricted to the preimage in `V` when that
preimage contains no limits, is a geometric quotient. -/
theorem geometricQuotient_openPreimage_of_no_limit
    {V X Q : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    (x : X ⟶ 𝐒) {G' : Over 𝐒} [GrpObj G'] [ModObj G' (Over.mk x)] (e : 𝐆 ≅ G')
    (j : Over.mk v ⟶ Over.mk x) [IsOpenImmersion j.left]
    (hj : γ[𝐆, Over.mk v] ≫ j = (e.hom ⊗ₘ j) ≫ γ[G', Over.mk x])
    (S : X.Opens) (act : ModObj G' (Over.mk (S.ι ≫ x)))
    (hact : act.smul ≫ (Over.homMk S.ι rfl : Over.mk (S.ι ≫ x) ⟶ Over.mk x) =
      (G' ◁ (Over.homMk S.ι rfl : Over.mk (S.ι ≫ x) ⟶ Over.mk x)) ≫ γ[G', Over.mk x])
    (y : Q ⟶ 𝐒) [IsSeparated y] (f : Over.mk (S.ι ≫ x) ⟶ Over.mk y)
    (hf : act.smul ≫ f = snd G' _ ≫ f)
    (hgood : affineGoodQuotient G' (Over.mk (S.ι ≫ x)) (Over.mk y) act f hf)
    (W : V.Opens) (hW : (W : Set V).Nonempty) (hS : S = j.left.opensFunctor.obj W)
    (b : Bool) (hno : ∀ s t : closedPoints V, s.val ∈ W → t.val ∈ W →
      ¬(OrbitLimits.construction v normal).val.2.2.2.2.2.1 b s t) :
    letI := action v
    ∃ (stable : ∀ (u : ℂˣ) (s : closedPoints V),
        s.val ∈ j.left ⁻¹ᵁ S → (u • s).val ∈ j.left ⁻¹ᵁ S)
      (g : Over.mk ((j.left ⁻¹ᵁ S).ι ≫ v) ⟶ Over.mk y),
      g.left = j.left.resLE S (j.left ⁻¹ᵁ S) le_rfl ≫ f.left ∧
      (quotients v normal).2.2.1 (j.left ⁻¹ᵁ S) stable y g := by
  have hPW : j.left ⁻¹ᵁ S = W := by
    rw [hS]
    exact j.left.preimage_image_eq W
  have hrange : S ≤ j.left.opensRange := by
    rw [hS]
    exact j.left.image_le_opensRange W
  obtain ⟨stable, g, hg, hgq, hgg⟩ := affineGoodQuotient_openPreimage_of_equivariant v x e j hj
    S hrange act hact f hf hgood
  have hne : Nonempty (j.left ⁻¹ᵁ S).toScheme := by
    rw [hPW]
    exact hW.to_subtype
  have : IsIntegral (Over.mk v).left := ‹IsIntegral V›
  have : IsIntegral (j.left ⁻¹ᵁ S).toScheme := isIntegral_of_isOpenImmersion (j.left ⁻¹ᵁ S).ι
  have hno' : ∀ s t : closedPoints V, s.val ∈ j.left ⁻¹ᵁ S → t.val ∈ j.left ⁻¹ᵁ S →
      ¬(OrbitLimits.construction v normal).val.2.2.2.2.2.1 b s t := by
    rw [hPW]
    exact hno
  refine ⟨stable, g, hg, ?_⟩
  exact geometricQuotient_of_affineGoodQuotient_of_no_limit_in v normal (j.left ⁻¹ᵁ S) stable y g
    hgq hgg b hno'

/-- A chamber quotient restricted to an open of the cobordism which contains no limits is a
geometric quotient. -/
theorem geometricQuotient_of_chamber
    {V : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X Y : Scheme.{0}} {x : X ⟶ 𝐒} {y : Y ⟶ 𝐒} [IsSeparated y]
    [ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk y)]
    {p : Over.mk x ⟶ Over.mk y}
    {A : CommMon (GradedObject ℕ Y.Modules)} [∀ d, (A.X d).IsQuasicoherent]
    {i : X ⟶ A.relativeProj} [IsClosedImmersion i] {hi : i ≫ A.relativeProjToBase = p.left}
    {weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W)}
    {m : ℕ} {a : Fin m → ℤ}
    (c : EmbeddedRelativeGitChamberData x y p A i hi weight m a)
    (r : ℤ) (hr : r ∈ c.chamber.twists)
    (e : 𝐆 ≅ (splitTorusOver 𝐒 (Fin 1)).X)
    (j : Over.mk v ⟶ Over.mk x) [IsOpenImmersion j.left]
    (hj : γ[𝐆, Over.mk v] ≫ j =
      (e.hom ⊗ₘ j) ≫ γ[(splitTorusOver 𝐒 (Fin 1)).X, Over.mk x])
    (W : V.Opens) (hW : (W : Set V).Nonempty)
    (hS : c.chamber.semistableLocus r hr = j.left.opensFunctor.obj W)
    (b : Bool) (hno : ∀ s t : closedPoints V, s.val ∈ W → t.val ∈ W →
      ¬(OrbitLimits.construction v normal).val.2.2.2.2.2.1 b s t) :
    letI := action v
    ∃ (stable : ∀ (u : ℂˣ) (s : closedPoints V),
        s.val ∈ j.left ⁻¹ᵁ c.chamber.semistableLocus r hr →
        (u • s).val ∈ j.left ⁻¹ᵁ c.chamber.semistableLocus r hr)
      (g : Over.mk ((j.left ⁻¹ᵁ c.chamber.semistableLocus r hr).ι ≫ v) ⟶
        Over.mk ((c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase ≫ y)),
      g.left = j.left.resLE (c.chamber.semistableLocus r hr)
          (j.left ⁻¹ᵁ c.chamber.semistableLocus r hr) le_rfl ≫
        (c.coordinateQuotientMap r hr).left ∧
      (quotients v normal).2.2.1 (j.left ⁻¹ᵁ c.chamber.semistableLocus r hr) stable
        ((c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase ≫ y) g := by
  obtain ⟨f, hf, act, hact, hfq, hfg⟩ := c.coordinateQuotientMap_affineGoodQuotient r hr
  have : IsSeparated ((c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase ≫ y) :=
    inferInstance
  rw [← hf]
  exact geometricQuotient_openPreimage_of_no_limit v normal x e j hj
    (c.chamber.semistableLocus r hr) act hact
    ((c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase ≫ y) f hfq hfg
    W hW hS b hno

end HodgeAtoms
