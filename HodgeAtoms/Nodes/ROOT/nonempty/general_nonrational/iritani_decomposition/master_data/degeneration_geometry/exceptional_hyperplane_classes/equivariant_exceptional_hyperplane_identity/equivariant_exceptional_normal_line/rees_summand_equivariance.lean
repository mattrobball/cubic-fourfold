module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.rees_component_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.tautological_inclusion_assembly

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback
local notation "pc" => Scheme.Modules.pullbackComp
local notation "unit" => Scheme.Modules.pullbackObjUnitIso

private theorem isoCancelChase {C : Type*} [Category C] {A B E F G H : C} (i : A ≅ B)
    (x : B ⟶ E) (l : E ⟶ F) (c : A ⟶ G) (j : G ⟶ H) (y : H ⟶ F) (d : B ⟶ H)
    (hn : c ≫ j = i.hom ≫ d) (h : (i.hom ≫ x) ≫ l = c ≫ j ≫ y) : x ≫ l = d ≫ y := by
  rw [← cancel_epi i.hom, ← Category.assoc, h, reassoc_of% hn]

private theorem pastedChase {C : Type*} [Category C] {a b c d e f g : C} (x : a ⟶ b)
    (y : b ⟶ c) (p : c ⟶ d) (s : d ⟶ e) (t : e ⟶ f) (k : f ⟶ g) {xy : a ⟶ c} {r : a ⟶ f}
    (hxy : xy = x ≫ y) (h : xy ≫ p ≫ s ≫ t = r) : x ≫ y ≫ p ≫ s ≫ t ≫ k = r ≫ k := by
  subst h hxy
  simp only [Category.assoc]

private theorem chainChase {C : Type*} [Category C] {a b c d e f g : C} (x₁ : a ⟶ b)
    (x₂ : b ⟶ c) (x₃ : c ⟶ d) (x₄ : d ⟶ e) (t : e ⟶ f) {y₁ : a ⟶ g} {y₂ : g ⟶ d}
    {y₃ : d ⟶ e} (h : x₁ ≫ x₂ ≫ x₃ ≫ x₄ = y₁ ≫ y₂ ≫ y₃) :
    x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ t = y₁ ≫ (y₂ ≫ y₃) ≫ t := by
  have h' := congrArg (· ≫ t) h
  simpa only [Category.assoc] using h'

private theorem groupChase {C : Type*} [Category C] {a b c d e f : C} (x : a ⟶ b)
    (y : b ⟶ c) (z : c ⟶ d) (j : d ⟶ e) (k : e ⟶ f) {t : d ⟶ f} (h : t = j ≫ k) :
    x ≫ y ≫ z ≫ t = (x ≫ y ≫ z) ≫ j ≫ k := by
  subst h
  simp only [Category.assoc]

/-- The Rees quotient on a summand coming from the conormal sheaf of an invariant centre is
equivariant. -/
theorem reesSummand_equivariant {D W P W' I0 Yp Z0 X0 : Scheme.{0}} {j : D ⟶ W}
    [IsClosedImmersion j] {j' : P ⟶ W'} [IsClosedImmersion j'] {a q : P ⟶ D} {aW qW : W' ⟶ W}
    [Flat qW] (ha : j' ≫ aW = a ≫ j) (sq' : IsPullback j' q qW j)
    {πC : D ⟶ I0} {i : I0 ⟶ Yp} [IsClosedImmersion i] {bl : W ⟶ Yp}
    (sq : IsPullback j πC bl i)
    {eZ : I0 ⟶ Z0} {G : Z0.Modules} (split : (pback eZ).obj G ⟶ i.conormal.obj)
    {L : W.Modules} (e0 : j.ker.sheaf ≅ L)
    (linM : (pback a).obj ((pback j).obj L) ⟶ (pback q).obj ((pback j).obj L))
    (hk : (pback a).map (j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom) ≫ linM ≫
        (pback q).map ((pback j).map e0.inv ≫ j.conormalObjIsoPullbackKer.inv) ≫
          Stack.conormalSquareMap sq'.w = Stack.conormalSquareMap ha)
    {β : Yp ⟶ X0} {ζ : Z0 ⟶ X0} [IsClosedImmersion ζ] (hx : i ≫ β = eZ ≫ ζ)
    (hθ : a ≫ (πC ≫ eZ) = q ≫ (πC ≫ eZ)) (hβ : aW ≫ (bl ≫ β) = qW ≫ (bl ≫ β))
    {M0 : Z0.Modules} (m : ζ.conormal.obj ≅ M0) (mG : M0 ⟶ G)
    (hm : (pback eZ).map (m.hom ≫ mG) ≫ split = Stack.conormalSquareMap hx)
    (reesQuot : (pback (πC ≫ eZ)).obj G ⟶ (pback j).obj L)
    (hrees : reesQuot = (pc πC eZ).inv.app G ≫ (pback πC).map split ≫
      Stack.conormalCartesianMap sq ≫ j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom) :
    (pback a).map ((pback (πC ≫ eZ)).map mG ≫ reesQuot) ≫ linM =
      ((pc a (πC ≫ eZ)).hom.app M0 ≫ (Scheme.Modules.pullbackCongr hθ).hom.app M0 ≫
        (pc q (πC ≫ eZ)).inv.app M0) ≫
        (pback q).map ((pback (πC ≫ eZ)).map mG ≫ reesQuot) := by
  have hc : j ≫ bl ≫ β = (πC ≫ eZ) ≫ ζ := by
    rw [← Category.assoc, sq.w, Category.assoc, hx, Category.assoc]
  have hcomp : (pback (πC ≫ eZ)).map m.hom ≫ (pback (πC ≫ eZ)).map mG ≫ reesQuot =
      Stack.conormalSquareMap hc ≫ j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom := by
    have h1 := reesComponent_conormal sq.w split hx (m.hom ≫ mG) hm hc
    rw [hrees, conormalCartesianMap_eq_squareMap sq]
    exact pastedChase _ _ _ _ _ _ ((pback (πC ≫ eZ)).map_comp _ _) h1
  have heq := conormalSquareMap_equivariant ha sq' e0 linM hk hc hθ hβ
  rw [← hcomp] at heq
  have hn : ((pc a (πC ≫ eZ)).hom.app ζ.conormal.obj ≫
        (Scheme.Modules.pullbackCongr hθ).hom.app ζ.conormal.obj ≫
        (pc q (πC ≫ eZ)).inv.app ζ.conormal.obj) ≫ (pback q).map ((pback (πC ≫ eZ)).map m.hom) =
      (pback a).map ((pback (πC ≫ eZ)).map m.hom) ≫
        ((pc a (πC ≫ eZ)).hom.app M0 ≫ (Scheme.Modules.pullbackCongr hθ).hom.app M0 ≫
          (pc q (πC ≫ eZ)).inv.app M0) :=
    (NatTrans.naturality ((pc a (πC ≫ eZ)).hom ≫ (Scheme.Modules.pullbackCongr hθ).hom ≫
      (pc q (πC ≫ eZ)).inv) m.hom).symm
  refine isoCancelChase ((pback a).mapIso ((pback (πC ≫ eZ)).mapIso m)) _ _ _ _ _ _ hn ?_
  refine (congrArg (· ≫ linM) ((pback a).map_comp _ _).symm).trans (heq.trans ?_)
  exact groupChase _ _ _ _ _ ((pback q).map_comp _ _)

private theorem weightMapChase {C C' : Type*} [Category C] [Category C'] (Fa Fq : C ⥤ C')
    {x y z : C} (K : x ⟶ y) (V : y ⟶ z) (R : x ⟶ z) (hR : R = K ≫ V)
    (l : Fa.obj z ⟶ Fq.obj z) (cs : Fa.obj y ⟶ Fq.obj y) (σ : Fq.obj y ⟶ Fq.obj y)
    (cθ : Fa.obj x ⟶ Fq.obj x) (σ' : Fq.obj x ⟶ Fq.obj x)
    (h : Fa.map V ≫ l = (cs ≫ σ) ≫ Fq.map V) (hk : Fa.map K ≫ cs = cθ ≫ Fq.map K)
    (hσ : σ' ≫ Fq.map K = Fq.map K ≫ σ) : Fa.map R ≫ l = (cθ ≫ σ') ≫ Fq.map R := by
  subst hR
  rw [Fa.map_comp, Fq.map_comp]
  simp only [Category.assoc] at h ⊢
  rw [h, reassoc_of% hk, reassoc_of% hσ]

/-- The Rees quotient on the summand coming from the time coordinate of the chart is equivariant
up to the weight of that coordinate. -/
theorem reesTimeSummand_equivariant {D W P W' I0 Yp Z0 S0 L1 : Scheme.{0}} {j : D ⟶ W}
    [IsClosedImmersion j] {j' : P ⟶ W'} [IsClosedImmersion j'] {a q : P ⟶ D} {aW qW : W' ⟶ W}
    [Flat qW] (ha : j' ≫ aW = a ≫ j) (sq' : IsPullback j' q qW j)
    {πC : D ⟶ I0} {i : I0 ⟶ Yp} [IsClosedImmersion i] {bl : W ⟶ Yp}
    (sq : IsPullback j πC bl i)
    {eZ : I0 ⟶ Z0} {G : Z0.Modules} (split : (pback eZ).obj G ⟶ i.conormal.obj)
    {L : W.Modules} (e0 : j.ker.sheaf ≅ L)
    (linM : (pback a).obj ((pback j).obj L) ⟶ (pback q).obj ((pback j).obj L))
    (hk : (pback a).map (j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom) ≫ linM ≫
        (pback q).map ((pback j).map e0.inv ≫ j.conormalObjIsoPullbackKer.inv) ≫
          Stack.conormalSquareMap sq'.w = Stack.conormalSquareMap ha)
    {zero : S0 ⟶ L1} [IsClosedImmersion zero] {fZ : Z0 ⟶ S0} {γ0 : Yp ⟶ L1}
    (ht : i ≫ γ0 = (eZ ≫ fZ) ≫ zero) {M0 : Z0.Modules} (k : M0 ⟶ 𝟙_ Z0.Modules) (md : M0 ⟶ G)
    (u : 𝟙_ S0.Modules ⟶ zero.conormal.obj)
    (htime : (pback eZ).map md ≫ split =
      (pback eZ).map k ≫ (unit eZ).hom ≫ (unit (eZ ≫ fZ)).inv ≫ (pback (eZ ≫ fZ)).map u ≫
        Stack.conormalSquareMap ht)
    (hθ : a ≫ (πC ≫ eZ) = q ≫ (πC ≫ eZ))
    (hs : a ≫ (πC ≫ eZ ≫ fZ) = q ≫ (πC ≫ eZ ≫ fZ))
    (U0 : L1.Opens) (g : Γ(zero.ker.sheaf, U0)) (hz : ⊤ ≤ zero ⁻¹ᵁ U0)
    (hv : Scheme.Modules.Hom.app u ⊤ (1 : Γ(S0, ⊤)) =
      Scheme.Modules.Hom.app zero.conormalObjIsoPullbackKer.inv ⊤
        (zero.pullbackSectionsLE zero.ker.sheaf U0 ⊤ hz g))
    (w : Γ(W', ⊤)) (hle : (qW ≫ bl ≫ γ0) ⁻¹ᵁ U0 ≤ (aW ≫ bl ≫ γ0) ⁻¹ᵁ U0)
    (hw : ((aW ≫ bl ≫ γ0).appLE U0 ((qW ≫ bl ≫ γ0) ⁻¹ᵁ U0) hle).hom
        ((zero.ker.sheafι.val.app (Opposite.op U0)).hom g) =
      W'.presheaf.map ((qW ≫ bl ≫ γ0) ⁻¹ᵁ U0).leTop.op w *
        ((qW ≫ bl ≫ γ0).appLE U0 ((qW ≫ bl ≫ γ0) ⁻¹ᵁ U0) le_rfl).hom
          ((zero.ker.sheafι.val.app (Opposite.op U0)).hom g))
    (reesQuot : (pback (πC ≫ eZ)).obj G ⟶ (pback j).obj L)
    (hrees : reesQuot = (pc πC eZ).inv.app G ≫ (pback πC).map split ≫
      Stack.conormalCartesianMap sq ≫ j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom) :
    (pback a).map ((pback (πC ≫ eZ)).map md ≫ reesQuot) ≫ linM =
      (((pc a (πC ≫ eZ)).hom.app M0 ≫ (Scheme.Modules.pullbackCongr hθ).hom.app M0 ≫
        (pc q (πC ≫ eZ)).inv.app M0) ≫
        Scheme.Modules.globalSectionsSmul ((pback q).obj ((pback (πC ≫ eZ)).obj M0))
          (j'.appTop w)) ≫
        (pback q).map ((pback (πC ≫ eZ)).map md ≫ reesQuot) := by
  have ht' : j ≫ bl ≫ γ0 = (πC ≫ eZ ≫ fZ) ≫ zero := by
    rw [← Category.assoc, sq.w, Category.assoc, ht]
    simp only [Category.assoc]
  have hcomp : (pback (πC ≫ eZ)).map md ≫ reesQuot =
      ((pback (πC ≫ eZ)).map k ≫ (unit (πC ≫ eZ)).hom ≫ (unit (πC ≫ eZ ≫ fZ)).inv) ≫
        ((pback (πC ≫ eZ ≫ fZ)).map u ≫ Stack.conormalSquareMap ht') ≫
          j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom := by
    have h1 := reesComponent_time sq.w split ht k md u htime ht'
    rw [hrees, conormalCartesianMap_eq_squareMap sq]
    have h2 := congrArg (· ≫ (j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom)) h1
    simp only [Category.assoc] at h2 ⊢
    exact h2
  exact weightMapChase (pback a) (pback q) _ _ _ hcomp _ _ _ _ _
    (conormalSquareMap_weighted_equivariant ha sq' e0 linM hk ht' hs U0 g hz u hv w hle hw)
    (timeUnit_compare (πC ≫ eZ) (πC ≫ eZ ≫ fZ) a q hθ hs k)
    (Scheme.Modules.globalSectionsSmul_naturality _ _)

end HodgeAtoms
