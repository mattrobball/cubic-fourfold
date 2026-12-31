module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Extension of morphisms into proper schemes over points whose local rings are valuation rings
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- A morphism over `V` from a nonempty open `D` of an integral scheme `X` to a proper `V`-scheme
`W` extends to an open neighbourhood of every point of `X` whose local ring is a valuation ring, and
the extension agrees with it over the intersection. -/
private theorem exists_local_extension_of_isProper {X W V : Scheme.{u}} [IsIntegral X] {p : W ⟶ V}
    [IsProper p] {g : X ⟶ V} {D : X.Opens} (hD : (D : Set X).Nonempty) {t : D.toScheme ⟶ W}
    (h : t ≫ p = D.ι ≫ g) (x : X) [ValuationRing (X.presheaf.stalk x)] :
    ∃ (U : X.Opens) (_ : x ∈ U) (f : U.toScheme ⟶ W),
      X.homOfLE (inf_le_left : U ⊓ D ≤ U) ≫ f = X.homOfLE (inf_le_right : U ⊓ D ≤ D) ≫ t := by
  have hgen : ∀ {O : X.Opens}, (O : Set X).Nonempty → genericPoint X ∈ O := fun {O} hO =>
    ((genericPoint_spec X).mem_open_set_iff O.isOpen).mpr (by rwa [Set.univ_inter])
  have hspec : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  let i₁ : Spec X.functionField ⟶ W := D.fromSpecStalkOfMem (genericPoint X) (hgen hD) ≫ t
  have hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk x) X.functionField))) p (X.fromSpecStalk x ≫ g) := by
    constructor
    change _ = Spec.map (X.presheaf.stalkSpecializes hspec) ≫ X.fromSpecStalk x ≫ g
    rw [Category.assoc, h, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  have hex : ValuativeCriterion.Existence p := by
    have : (ValuativeCriterion.Existence ⊓ @QuasiCompact) p := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact this.1
  obtain ⟨⟨l⟩⟩ := hex
    (@ValuativeCommSq.mk _ _ p (X.presheaf.stalk x) (X.presheaf.stalk x).commRing
      inferInstance inferInstance X.functionField _ _ inferInstance i₁ _ hsq)
  obtain ⟨U, hxU, f, hf, hfp⟩ := spread_out_of_isGermInjective' g p (x := x) l.l l.fac_right
  refine ⟨U, hxU, f, ?_⟩
  have hUD : genericPoint X ∈ U ⊓ D := ⟨hgen ⟨x, hxU⟩, hgen hD⟩
  let i : Spec X.functionField ⟶ (U ⊓ D).toScheme :=
    (U ⊓ D).fromSpecStalkOfMem (genericPoint X) hUD
  have hi : i ≫ (U ⊓ D).ι = X.fromSpecStalk (genericPoint X) :=
    (U ⊓ D).fromSpecStalkOfMem_ι (genericPoint X) hUD
  have hdom : IsDominant i := by
    have : IsDominant (i ≫ (U ⊓ D).ι) := by
      rw [hi]
      exact isDominant_fromSpecStalk_genericPoint
    exact IsDominant.of_comp_of_isOpenImmersion i (U ⊓ D).ι
  refine ext_of_isDominant_of_isSeparated p ?_ i ?_
  · rw [Category.assoc, Category.assoc, hfp, h, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
  · have h1 : i ≫ X.homOfLE (inf_le_left : U ⊓ D ≤ U) =
        Spec.map (X.presheaf.stalkSpecializes hspec) ≫ U.fromSpecStalkOfMem x hxU := by
      rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, hi, Category.assoc,
        Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    have h2 : i ≫ X.homOfLE (inf_le_right : U ⊓ D ≤ D) =
        D.fromSpecStalkOfMem (genericPoint X) (hgen hD) := by
      rw [← cancel_mono D.ι, Category.assoc, Scheme.homOfLE_ι, hi,
        Scheme.Opens.fromSpecStalkOfMem_ι]
    rw [reassoc_of% h1, reassoc_of% h2, ← hf]
    exact l.fac_left

/-- Let `X` be an integral scheme, `D` a nonempty open such that the local rings of `X` at the
points outside `D` are valuation rings, and `p : W ⟶ V` a proper morphism of separated schemes. For
`g : X ⟶ V`, every lift of the restriction of `g` to `D` along `p` extends to a lift of `g`. -/
theorem exists_extension_of_isProper {X W V : Scheme.{u}} [IsIntegral X] [W.IsSeparated]
    [V.IsSeparated] (p : W ⟶ V) [IsProper p] (g : X ⟶ V) {D : X.Opens}
    (hD : (D : Set X).Nonempty) (hval : ∀ x ∉ D, ValuationRing (X.presheaf.stalk x))
    (t : D.toScheme ⟶ W) (h : t ≫ p = D.ι ≫ g) :
    ∃ g' : X ⟶ W, D.ι ≫ g' = t ∧ g' ≫ p = g := by
  have hdense : ∀ {O : X.Opens}, (O : Set X).Nonempty → Dense (O : Set X) := fun {O} hO =>
    O.isOpen.dense hO
  let P : X.PartialMap W := ⟨D, hdense hD, t⟩
  let Q : X.PartialMap W := P.toRationalMap.toPartialMap
  have hQ : ∀ x, x ∈ Q.domain := by
    intro x
    change x ∈ P.toRationalMap.domain
    by_cases hx : x ∈ D
    · exact P.le_domain_toRationalMap hx
    · have := hval x hx
      obtain ⟨U, hxU, f, hf⟩ := exists_local_extension_of_isProper hD h x
      refine Scheme.RationalMap.mem_domain.mpr ⟨⟨U, hdense ⟨x, hxU⟩, f⟩, hxU, ?_⟩
      refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨U ⊓ D, ?_, inf_le_left, inf_le_right, ?_⟩
      · rw [TopologicalSpace.Opens.coe_inf]
        exact (hdense ⟨x, hxU⟩).inter_of_isOpen_left (hdense hD) U.isOpen
      · exact hf
  let s : X ⟶ Q.domain.toScheme := IsOpenImmersion.lift Q.domain.ι (𝟙 X) (by
    rintro x -
    rw [Scheme.Opens.range_ι]
    exact hQ x)
  have hs : s ≫ Q.domain.ι = 𝟙 X := IsOpenImmersion.lift_fac _ _ _
  have hDs : D.ι ≫ s = X.homOfLE (show D ≤ Q.domain from P.le_domain_toRationalMap) := by
    rw [← cancel_mono Q.domain.ι, Category.assoc, hs, Category.comp_id]
    exact (X.homOfLE_ι _).symm
  have hext : D.ι ≫ (s ≫ Q.hom) = t := by
    rw [← Category.assoc, hDs]
    exact P.toPartialMap_toRationalMap_restrict
  refine ⟨s ≫ Q.hom, hext, ?_⟩
  have hdom : IsDominant D.ι := Opens.isDominant_ι (hdense hD)
  refine ext_of_isDominant D.ι ?_
  rw [← Category.assoc, hext, h]

end HodgeAtoms
