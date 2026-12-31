module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.geometric_quotient_transport
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Two geometric quotients of the same stable open are isomorphic over any separated target
through which the two composites with the quotient maps agree. -/
theorem exists_iso_over_of_geometricQuotients
    {V : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Q₁ Q₂ : Scheme.{0}} (q₁ : Q₁ ⟶ 𝐒) (q₂ : Q₂ ⟶ 𝐒)
    (pi₁ : Over.mk (U.ι ≫ v) ⟶ Over.mk q₁) (pi₂ : Over.mk (U.ι ≫ v) ⟶ Over.mk q₂)
    (geo₁ : (quotients v normal).2.2.1 U stable q₁ pi₁)
    (geo₂ : (quotients v normal).2.2.1 U stable q₂ pi₂)
    {X : Scheme.{0}} (x : X ⟶ 𝐒) [IsSeparated x] (w₁ : Q₁ ⟶ X) (w₂ : Q₂ ⟶ X)
    (h : pi₁.left ≫ w₁ = pi₂.left ≫ w₂) :
    ∃ e : Q₁ ≅ Q₂, pi₁.left ≫ e.hom = pi₂.left ∧ e.hom ≫ w₂ = w₁ := by
  obtain ⟨e, he, -⟩ := exists_iso_of_geometricQuotients v normal U stable q₁ q₂ pi₁ pi₂ geo₁ geo₂
  refine ⟨e, he, ?_⟩
  have hQ₁ : IsIntegral Q₁ := geo₁.1
  have hdom : IsDominant pi₁.left := by
    have geo := geo₁
    rw [quotients_geometric_iff] at geo
    obtain ⟨-, -, -, -, -, htop, -, -⟩ := geo
    exact ⟨htop.surjective.denseRange⟩
  have hsep : X.IsSeparated := by
    have h3 : IsSeparated (x ≫ terminal.from 𝐒) := inferInstance
    exact ⟨by rwa [Subsingleton.elim (terminal.from X) (x ≫ terminal.from _)]⟩
  refine ext_of_isDominant pi₁.left ?_
  rw [← Category.assoc, he, h]

end

end HodgeAtoms
