module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.chamber_geometric

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- An equivariant map stays equivariant after the group action on the target is restricted
along an isomorphism of groups. -/
theorem equivariant_of_scalarRestriction
    {V X : Scheme.{0}} (v : V ⟶ 𝐒) (x : X ⟶ 𝐒) [ModObj 𝐆 (Over.mk v)] {G' : Over 𝐒} [GrpObj G']
    [ModObj 𝐆 (Over.mk x)] (e : G' ≅ 𝐆) [IsMonHom e.hom] (j : Over.mk v ⟶ Over.mk x)
    [IsModHom 𝐆 j] :
    letI := Mod.scalarRestriction e.hom (Over.mk x)
    γ[𝐆, Over.mk v] ≫ j = (e.symm.hom ⊗ₘ j) ≫ γ[G', Over.mk x] := by
  change γ[𝐆, Over.mk v] ≫ j = (e.symm.hom ⊗ₘ j) ≫ (e.hom ▷ Over.mk x) ≫ γ[𝐆, Over.mk x]
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, Iso.symm_hom, e.inv_hom_id, Category.comp_id,
    MonoidalCategory.id_tensorHom]
  exact IsModHom.smul_hom

/-- A geometric quotient stays one when its structure map to the base is rewritten. -/
theorem geometricQuotient_of_base_eq
    {V Y : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    (U : V.Opens)
    (s : letI := action v
      ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ U → (t • x).val ∈ U)
    (q q' : Y ⟶ 𝐒) (f : Over.mk (U.ι ≫ v) ⟶ Over.mk q) (hq : q' = q)
    (geo : (quotients v normal).2.2.1 U s q f) :
    letI := action v
    ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ U → (t • x).val ∈ U)
      (h : f.left ≫ q' = U.ι ≫ v),
      (quotients v normal).2.2.1 U stable q' (Over.homMk f.left h) := by
  subst hq
  exact ⟨s, Over.w f, geo⟩

/-- A chamber quotient restricted to an open of the cobordism which contains no limits is a
geometric quotient, written with the composite of the restriction and the quotient map. -/
theorem geometricQuotient_of_chamber_comp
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
      (h : (j.left.resLE (c.chamber.semistableLocus r hr)
            (j.left ⁻¹ᵁ c.chamber.semistableLocus r hr) le_rfl ≫
          (c.coordinateQuotientMap r hr).left) ≫
          (c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase ≫ y =
        (j.left ⁻¹ᵁ c.chamber.semistableLocus r hr).ι ≫ v),
      (quotients v normal).2.2.1 (j.left ⁻¹ᵁ c.chamber.semistableLocus r hr) stable
        ((c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase ≫ y)
        (Over.homMk (j.left.resLE (c.chamber.semistableLocus r hr)
            (j.left ⁻¹ᵁ c.chamber.semistableLocus r hr) le_rfl ≫
          (c.coordinateQuotientMap r hr).left) h) := by
  obtain ⟨stable, g, hg, geo⟩ := geometricQuotient_of_chamber v normal c r hr e j hj W hW hS b hno
  have h2 : (j.left.resLE (c.chamber.semistableLocus r hr)
          (j.left ⁻¹ᵁ c.chamber.semistableLocus r hr) le_rfl ≫
        (c.coordinateQuotientMap r hr).left) ≫
        (c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase ≫ y =
      (j.left ⁻¹ᵁ c.chamber.semistableLocus r hr).ι ≫ v := by
    rw [← hg]
    exact Over.w g
  refine ⟨stable, h2, ?_⟩
  have h1 : Over.homMk (U := Over.mk ((j.left ⁻¹ᵁ c.chamber.semistableLocus r hr).ι ≫ v))
      (V := Over.mk ((c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase ≫ y))
      (j.left.resLE (c.chamber.semistableLocus r hr)
          (j.left ⁻¹ᵁ c.chamber.semistableLocus r hr) le_rfl ≫
        (c.coordinateQuotientMap r hr).left) h2 = g :=
    Over.OverMorphism.ext hg.symm
  rw [h1]
  exact geo

end HodgeAtoms
