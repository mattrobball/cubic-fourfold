module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_piece
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst

/-! # Functions on a stack of sections glued from two pieces

A family of schemes over `Q` that is, at every object, the pushout of two closed pieces along a section
gives a stack of sections whose functions are the pairs of functions on the two pieces that agree on
`Q`. -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {Q U L R : StackInGroupoids.{0}} {π : U.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
  {πL : L.toSchPseudofunctor ⟶ Q.toSchPseudofunctor} {πR : R.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
  {K KL KR : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{0}} {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
    IsPullback (K.map f) (b z) (b w) f.base}
  {bL : ∀ z, KL.obj z ⟶ z.base}
  {hL : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
    IsPullback (KL.map f) (bL z) (bL w) f.base}
  {bR : ∀ z, KR.obj z ⟶ z.base}
  {hR : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
    IsPullback (KR.map f) (bR z) (bR w) f.base}

set_option quotPrecheck false in
/-- The object of `Q` over `T` given by a map from `T`. -/
local notation "top(" a "," T ")" =>
  Prefunctor.obj (Functor.toPrefunctor (CoGrothendieck.map a)) (CoGrothendieck.mk T
    (⟨⟨𝟙 T⟩⟩ : (StackInGroupoids.toSchPseudofunctor (schemeStack T)).obj ⟨op T⟩))

/-- The family of the test schemes themselves is cartesian. -/
private theorem base_isPullback {Q : StackInGroupoids.{0}} {z w : CoGrothendieck Q.toSchPseudofunctor}
    (f : z ⟶ w) :
    IsPullback ((CoGrothendieck.forget Q.toSchPseudofunctor).map f) (𝟙 z.base) (𝟙 w.base) f.base := by
  change IsPullback f.base (𝟙 z.base) (𝟙 w.base) f.base
  exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩

/-- A stack is the stack of sections of the family of the test schemes themselves. -/
private theorem exists_baseStack (Q : StackInGroupoids.{0}) :
    ∃ B : SectionStack (Q := Q.toSchPseudofunctor) (CoGrothendieck.forget Q.toSchPseudofunctor)
      (fun z => 𝟙 z.base) (fun f => base_isPullback f) (𝟙 Q.toSchPseudofunctor),
      ∀ w, (B.point w).1 = 𝟙 _ := by
  refine exists_sectionStack_of_points (CoGrothendieck.forget Q.toSchPseudofunctor) (fun z => 𝟙 z.base)
    (fun f => base_isPullback f) (𝟙 Q.toSchPseudofunctor) (fun w => 𝟙 w.base) (fun _ => Category.comp_id _)
    ?_ ?_ ?_
  · intro w w' f
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro T u u' θ _
    exact ⟨θ, rfl, fun _ h => h⟩
  · intro T m s hs
    refine ⟨m, Iso.refl _, ?_⟩
    have hs' : s = 𝟙 T := (Category.comp_id s).symm.trans hs
    subst hs'
    exact Category.id_comp _

/-- **Functions on a stack of sections glued from two pieces.** -/
theorem exists_glued_sections (hQ : IsDeligneMumford Q) (hU : IsDeligneMumford U)
    (hL' : IsDeligneMumford L) (hR' : IsDeligneMumford R) (A : SectionStack K b h π)
    (BL : SectionStack KL bL hL πL) (BR : SectionStack KR bR hR πR) (φL : KL ⟶ K) (φR : KR ⟶ K)
    (oL : ∀ z, φL.app z ≫ b z = bL z) (oR : ∀ z, φR.app z ≫ b z = bR z)
    (mL : CoGrothendieck.forget Q.toSchPseudofunctor ⟶ KL)
    (mR : CoGrothendieck.forget Q.toSchPseudofunctor ⟶ KR) (sL : ∀ z, mL.app z ≫ bL z = 𝟙 _)
    (cL : ∀ z, IsClosedImmersion (φL.app z)) (cR : ∀ z, IsClosedImmersion (φR.app z))
    (dL : ∀ z, IsClosedImmersion (mL.app z)) (dR : ∀ z, IsClosedImmersion (mR.app z))
    (po : ∀ z, IsPushout (mL.app z) (mR.app z) (φL.app z) (φR.app z)) :
    ∃ (l : L.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (r : R.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
      (s : Q.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (εL : l ≫ π ≅ πL) (εR : r ≫ π ≅ πR)
      (ε : s ≫ π ≅ 𝟙 Q.toSchPseudofunctor),
      (∀ w, (A.point ((CoGrothendieck.map l).obj w)).1 ≫ K.map ((coGrothendieckMapIso εL).hom.app w) =
        (BL.point w).1 ≫ φL.app _) ∧
      (∀ w, (A.point ((CoGrothendieck.map r).obj w)).1 ≫ K.map ((coGrothendieckMapIso εR).hom.app w) =
        (BR.point w).1 ≫ φR.app _) ∧
      (∀ w, (A.point ((CoGrothendieck.map s).obj w)).1 ≫ K.map ((coGrothendieckMapIso ε).hom.app w) =
        mR.app _ ≫ φR.app ((CoGrothendieck.map (𝟙 Q.toSchPseudofunctor)).obj w)) ∧
      FunctionsGlue hU hL' hR' hQ l r s := by
  obtain ⟨B, hB⟩ := exists_baseStack Q
  let μ := mL ≫ φL
  have oμ (z) : μ.app z ≫ b z = 𝟙 _ := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (oL z)).trans (sL z))
  obtain ⟨l, εL, el⟩ := A.exists_pushforward BL φL oL
  obtain ⟨r, εR, er⟩ := A.exists_pushforward BR φR oR
  obtain ⟨s, ε, es⟩ := A.exists_pushforward B μ oμ
  refine ⟨l, r, s, εL, εR, ε, el, er, fun w => (es w).trans ?_, ?_⟩
  · refine (congrArg (· ≫ μ.app _) (hB w)).trans ((Category.id_comp _).trans ?_)
    exact (po _).w
  obtain ⟨T, a, ha, ha'⟩ := hQ.exists_etale_atlas
  obtain ⟨v, hv, k, -, hk⟩ := A.exists_chart a (𝟙 _) _ (Category.id_comp _)
  have := cL top(a,T)
  have := cR top(a,T)
  have := dL top(a,T)
  have := dR top(a,T)
  exact structureSheaf_glued_square hU hL' hR' hQ l r s v
    (isRepresentableWith_fst_of_isTwoCartesian hv ha) (isRepresentableWith_fst_of_isTwoCartesian hv ha')
    (po top(a,T)) (A.exists_piece_square BL φL oL l εL el v k hk) (A.exists_piece_square BR φR oR r εR er v k hk)
    (A.exists_piece_square B μ oμ s ε es v k hk)

end HodgeAtoms.Stack
