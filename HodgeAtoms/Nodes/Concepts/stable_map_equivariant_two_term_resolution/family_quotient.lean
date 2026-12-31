module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.same_quotient
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.GrassmannianPoint
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Representability

public section
universe u
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.Grassmannian Stacks.AlgebraicGeometry.ProjectiveQuot

namespace HodgeAtoms.Stack

/-- If the two pullbacks of a presented quotient agree, they have the same class. -/
theorem classifying_of_sameQuotient {H T : Scheme.{u}} {k n : ℕ} (a b : T ⟶ H)
    (q : QuotientPresentation H k n) (h : SameQuotient a b q.map) :
    (⟦pullbackPresentation a q⟧ : Points T k n) = ⟦pullbackPresentation b q⟧ := by
  obtain ⟨θ, hθ⟩ := (sameQuotient_iff a b q.map).mp h
  obtain ⟨ea, ha⟩ := pullbackPresentation_isPullback a q
  obtain ⟨eb, hb⟩ := pullbackPresentation_isPullback b q
  have ha' := (Iso.inv_comp_eq (pullbackFreeIso a n)).mpr ha
  have hb' := (Iso.inv_comp_eq (pullbackFreeIso b n)).mpr hb
  refine Quotient.sound (.rel _ _ ⟨ea.symm ≪≫ θ ≪≫ eb, ?_⟩)
  refine (congrArg (fun k => k ≫ ea.inv ≫ θ.hom ≫ eb.hom) ha'.symm).trans (Eq.trans ?_ hb')
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k => (pullbackFreeIso a n).inv ≫ k) ((Category.assoc _ _ _).trans
    (congrArg (fun k => _ ≫ k) (ea.hom_inv_id_assoc (θ.hom ≫ eb.hom))))).trans ?_
  refine Eq.trans ?_ ((congrArg (fun k => k ≫ eb.hom) hθ).trans (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) (Category.assoc _ _ _))).symm

/-- A flat family of quotients on projective space with a fixed Hilbert polynomial is determined
by its direct image quotient: if two pullbacks of the direct image quotient agree, so do the two
pullbacks of the family. -/
theorem baseChange_eq_of_sameQuotient {H : Scheme.{u}} {n r : ℕ} {P : Polynomial ℚ}
    (hp : quotRank.{u} n r P ≤ freeRank.{u} n r (regularityIndex.{u} n r P))
    {K : Subobject (freeModule n r H)} (hK : K ∈ hilbertFamilies n r P H) {T : Scheme.{u}}
    (a b : T ⟶ H) (h : SameQuotient a b (grassmannianPresentation hp hK).map) :
    baseChange a K = baseChange b K := by
  have ha := Quotient.sound (s := quotientPresentationSetoid _ _ _)
    (.rel _ _ (grassmannianPresentation_baseChange hp a hK))
  have hb := Quotient.sound (s := quotientPresentationSetoid _ _ _)
    (.rel _ _ (grassmannianPresentation_baseChange hp b hK))
  have hab := ha.symm.trans ((classifying_of_sameQuotient a b _ h).trans hb)
  have hG : toGrassmannian hp (baseChange_mem_hilbertFamilies a hK) =
      toGrassmannian hp (baseChange_mem_hilbertFamilies b hK) :=
    congrArg (fun q => (schemeRepresentableBy _ _).homEquiv.symm
      (((functorData _ _).objEquiv T).symm q)) hab
  exact (ofFamily_toGrassmannian hp _).symm.trans
    ((congrArg ofFamily hG).trans (ofFamily_toGrassmannian hp _))

/-- The module of the direct image quotient of a family commutes with pullback. -/
theorem nonempty_pullback_grassmannianPresentation_target {H U : Scheme.{u}} {n r : ℕ}
    {P : Polynomial ℚ}
    (hp : quotRank.{u} n r P ≤ freeRank.{u} n r (regularityIndex.{u} n r P))
    {K : Subobject (freeModule n r H)} (hK : K ∈ hilbertFamilies n r P H) (g : U ⟶ H) :
    Nonempty ((Scheme.Modules.pullback g).obj (grassmannianPresentation hp hK).target ≅
      (Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.projectiveSpaceOver n U ↘ U)).obj
        (twist (regularityIndex.{u} n r P : ℤ) (quotient (baseChange g K)))) := by
  obtain ⟨e, -⟩ := pullbackPresentation_isPullback g (grassmannianPresentation hp hK)
  obtain ⟨e', -⟩ := grassmannianPresentation_baseChange hp g hK
  exact ⟨e ≪≫ e'⟩

end HodgeAtoms.Stack
