module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_equivariance

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback
local notation "pc" => Scheme.Modules.pullbackComp
local notation "unit" => Scheme.Modules.pullbackObjUnitIso

private theorem map_comp_five {C E : Type*} [Category C] [Category E] (F : C ⥤ E)
    {a b c d e f : C} (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d) (t : d ⟶ e) (v : e ⟶ f) :
    F.map (x ≫ y ≫ z ≫ t ≫ v) = F.map x ≫ F.map y ≫ F.map z ≫ F.map t ≫ F.map v := by
  simp only [Functor.map_comp]

private theorem unit_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) :
    (Scheme.Modules.pullbackCongr h).hom.app (𝟙_ Y.Modules) ≫ (unit g).hom = (unit f).hom := by
  subst h
  exact Category.id_comp _

private theorem unitCompareChase {C : Type*} [Category C] {A B E F G H I : C}
    (au : A ⟶ B) (ua : B ⟶ E) (cpa : A ⟶ F) (cg : F ⟶ G) (cqi : G ⟶ H) (qu : H ⟶ I)
    (uq : I ⟶ E) (cpai : F ⟶ A) (uaθ : F ⟶ E) (uqθ : G ⟶ E) (h1 : cpai ≫ au ≫ ua = uaθ)
    (h2 : cqi ≫ qu ≫ uq = uqθ) (h3 : cg ≫ uqθ = uaθ) (h4 : cpa ≫ cpai = 𝟙 A) :
    au ≫ ua = (cpa ≫ cg ≫ cqi) ≫ qu ≫ uq := by
  simp only [Category.assoc]
  rw [h2, h3, ← h1, reassoc_of% h4]

private theorem unit_compare {D Z X : Scheme.{0}} (θ : D ⟶ Z) (a q : X ⟶ D)
    (h : a ≫ θ = q ≫ θ) :
    (pback a).map (unit θ).hom ≫ (unit a).hom =
      ((pc a θ).hom.app (𝟙_ Z.Modules) ≫ (Scheme.Modules.pullbackCongr h).hom.app (𝟙_ Z.Modules) ≫
        (pc q θ).inv.app (𝟙_ Z.Modules)) ≫ (pback q).map (unit θ).hom ≫ (unit q).hom :=
  unitCompareChase _ _ _ _ _ _ _ _ _ _ (Scheme.Modules.pullbackObjUnitIso_comp a θ)
    (Scheme.Modules.pullbackObjUnitIso_comp q θ) (unit_congr h)
    ((pc a θ).hom_inv_id_app (𝟙_ Z.Modules))

/-- The Rees quotient on a component coming from the conormal sheaf of a second closed immersion
is the conormal map of the composite square. -/
theorem reesComponent_conormal {D W I0 Yp Z0 X0 : Scheme.{0}} {j : D ⟶ W} [IsClosedImmersion j]
    {πC : D ⟶ I0} {i : I0 ⟶ Yp} {bl : W ⟶ Yp} [IsClosedImmersion i] (w : j ≫ bl = πC ≫ i)
    {eZ : I0 ⟶ Z0} {G : Z0.Modules} (split : (pback eZ).obj G ⟶ i.conormal.obj)
    {β : Yp ⟶ X0} {ζ : Z0 ⟶ X0} [IsClosedImmersion ζ] (hx : i ≫ β = eZ ≫ ζ)
    (m : ζ.conormal.obj ⟶ G) (hsplit : (pback eZ).map m ≫ split = Stack.conormalSquareMap hx)
    (hc : j ≫ bl ≫ β = (πC ≫ eZ) ≫ ζ) :
    (pback (πC ≫ eZ)).map m ≫ (pc πC eZ).inv.app G ≫ (pback πC).map split ≫
        Stack.conormalSquareMap w =
      Stack.conormalSquareMap hc := by
  have hpast := conormalSquareMap_pasting hx w hc
  have hnat : (pback (πC ≫ eZ)).map m ≫ (pc πC eZ).inv.app G =
      (pc πC eZ).inv.app ζ.conormal.obj ≫ (pback πC).map ((pback eZ).map m) :=
    (pc πC eZ).inv.naturality m
  have h1 : (pback πC).map ((pback eZ).map m) ≫ (pback πC).map split ≫
      Stack.conormalSquareMap w =
      (pc πC eZ).hom.app ζ.conormal.obj ≫ Stack.conormalSquareMap hc := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (((pback πC).map_comp _ _).symm.trans
      (congrArg (pback πC).map hsplit))).trans hpast
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans ?_)
  exact (pc πC eZ).inv_hom_id_app_assoc _ _

private theorem timeChain {C : Type*} [Category C] {A B E F G H I J K L N M P Q : C}
    (θmd : A ⟶ B) (pci : B ⟶ E) (πs : E ⟶ F) (csw : F ⟶ G) (pci0 : A ⟶ H) (πmd : H ⟶ E)
    (πk : H ⟶ I) (πue : I ⟶ J) (πuf : J ⟶ K) (πu : K ⟶ L) (πcs : L ⟶ F) (pch : K ⟶ M)
    (su : M ⟶ N) (pch' : L ⟶ N) (cst : N ⟶ G) (θk : A ⟶ P) (pci1 : P ⟶ I) (uθ : P ⟶ Q)
    (usi : Q ⟶ M) (h1 : θmd ≫ pci = pci0 ≫ πmd)
    (h2 : πmd ≫ πs = πk ≫ πue ≫ πuf ≫ πu ≫ πcs) (h3 : πcs ≫ csw = pch' ≫ cst)
    (h4 : πu ≫ pch' = pch ≫ su) (h5 : pci0 ≫ πk = θk ≫ pci1)
    (h6 : pci1 ≫ πue ≫ πuf ≫ pch = uθ ≫ usi) :
    θmd ≫ pci ≫ πs ≫ csw = (θk ≫ uθ ≫ usi) ≫ su ≫ cst := by
  rw [reassoc_of% h1, reassoc_of% h2, h3, reassoc_of% h4, reassoc_of% h5, reassoc_of% h6]
  simp only [Category.assoc]

private theorem unitFactorChase {C : Type*} [Category C] {P I J K M Q : C}
    (pci1 : P ⟶ I) (πue : I ⟶ J) (πuf : J ⟶ K) (πufi : K ⟶ J) (pch : K ⟶ M) (pchi : M ⟶ K)
    (uθ : P ⟶ Q) (us : M ⟶ Q) (usi : Q ⟶ M) (uπ : J ⟶ Q) (uπi : Q ⟶ J)
    (h1 : pci1 ≫ πue ≫ uπ = uθ) (h2 : pchi ≫ πufi ≫ uπ = us)
    (h4 : uπ ≫ uπi = 𝟙 J) (h6 : pchi ≫ pch = 𝟙 M)
    (h8 : usi ≫ us = 𝟙 Q) (h9 : πufi ≫ πuf = 𝟙 K) :
    pci1 ≫ πue ≫ πuf ≫ pch = uθ ≫ usi := by
  have e : pci1 ≫ πue = uθ ≫ uπi := by
    rw [← h1]
    simp only [Category.assoc, h4, Category.comp_id]
  have e2 : uπi ≫ πuf ≫ pch = usi := by
    have e3 : us ≫ uπi = pchi ≫ πufi := by
      rw [← h2]
      simp only [Category.assoc, h4, Category.comp_id]
    have e4 : uπi ≫ πuf ≫ pch = usi ≫ (us ≫ uπi) ≫ πuf ≫ pch := by
      have hus : usi ≫ us = 𝟙 Q := h8
      simp only [Category.assoc]
      rw [reassoc_of% hus]
    rw [e4, e3]
    simp only [Category.assoc]
    have h5' : πufi ≫ πuf = 𝟙 K := h9
    rw [reassoc_of% h5', h6, Category.comp_id]
  rw [reassoc_of% e, e2]

/-- The Rees quotient on the time component is the conormal class of the chart time coordinate
pulled back to the exceptional divisor. -/
theorem reesComponent_time {D W I0 Yp Z0 S0 L1 : Scheme.{0}} {j : D ⟶ W} [IsClosedImmersion j]
    {πC : D ⟶ I0} {i : I0 ⟶ Yp} {bl : W ⟶ Yp} [IsClosedImmersion i] (w : j ≫ bl = πC ≫ i)
    {eZ : I0 ⟶ Z0} {G : Z0.Modules} (split : (pback eZ).obj G ⟶ i.conormal.obj)
    {zero : S0 ⟶ L1} [IsClosedImmersion zero] {fZ : Z0 ⟶ S0} {γ0 : Yp ⟶ L1}
    (ht : i ≫ γ0 = (eZ ≫ fZ) ≫ zero) {M0 : Z0.Modules} (k : M0 ⟶ 𝟙_ Z0.Modules) (md : M0 ⟶ G)
    (u : 𝟙_ S0.Modules ⟶ zero.conormal.obj)
    (htime : (pback eZ).map md ≫ split =
      (pback eZ).map k ≫ (unit eZ).hom ≫ (unit (eZ ≫ fZ)).inv ≫ (pback (eZ ≫ fZ)).map u ≫
        Stack.conormalSquareMap ht)
    (ht' : j ≫ bl ≫ γ0 = (πC ≫ eZ ≫ fZ) ≫ zero) :
    (pback (πC ≫ eZ)).map md ≫ (pc πC eZ).inv.app G ≫ (pback πC).map split ≫
        Stack.conormalSquareMap w =
      ((pback (πC ≫ eZ)).map k ≫ (unit (πC ≫ eZ)).hom ≫ (unit (πC ≫ eZ ≫ fZ)).inv) ≫
        (pback (πC ≫ eZ ≫ fZ)).map u ≫ Stack.conormalSquareMap ht' := by
  have h1 : (pback (πC ≫ eZ)).map md ≫ (pc πC eZ).inv.app G =
      (pc πC eZ).inv.app M0 ≫ (pback πC).map ((pback eZ).map md) :=
    (pc πC eZ).inv.naturality md
  have h2 : (pback πC).map ((pback eZ).map md) ≫ (pback πC).map split =
      (pback πC).map ((pback eZ).map k) ≫ (pback πC).map (unit eZ).hom ≫
        (pback πC).map (unit (eZ ≫ fZ)).inv ≫ (pback πC).map ((pback (eZ ≫ fZ)).map u) ≫
        (pback πC).map (Stack.conormalSquareMap ht) := by
    exact ((pback πC).map_comp _ _).symm.trans ((congrArg (pback πC).map htime).trans
      (map_comp_five (pback πC) _ _ _ _ _))
  have h3 := conormalSquareMap_pasting ht w ht'
  have h4 : (pback πC).map ((pback (eZ ≫ fZ)).map u) ≫
      (pc πC (eZ ≫ fZ)).hom.app zero.conormal.obj =
      (pc πC (eZ ≫ fZ)).hom.app (𝟙_ S0.Modules) ≫ (pback (πC ≫ eZ ≫ fZ)).map u :=
    (pc πC (eZ ≫ fZ)).hom.naturality u
  have h5 : (pc πC eZ).inv.app M0 ≫ (pback πC).map ((pback eZ).map k) =
      (pback (πC ≫ eZ)).map k ≫ (pc πC eZ).inv.app (𝟙_ Z0.Modules) :=
    ((pc πC eZ).inv.naturality k).symm
  have h6 : (pc πC eZ).inv.app (𝟙_ Z0.Modules) ≫ (pback πC).map (unit eZ).hom ≫
      (pback πC).map (unit (eZ ≫ fZ)).inv ≫ (pc πC (eZ ≫ fZ)).hom.app (𝟙_ S0.Modules) =
      (unit (πC ≫ eZ)).hom ≫ (unit (πC ≫ eZ ≫ fZ)).inv :=
    unitFactorChase _ _ _ ((pback πC).map (unit (eZ ≫ fZ)).hom) _
      ((pc πC (eZ ≫ fZ)).inv.app (𝟙_ S0.Modules)) _ (unit (πC ≫ eZ ≫ fZ)).hom _
      (unit πC).hom (unit πC).inv (Scheme.Modules.pullbackObjUnitIso_comp πC eZ)
      (Scheme.Modules.pullbackObjUnitIso_comp πC (eZ ≫ fZ))
      (unit πC).hom_inv_id
      ((pc πC (eZ ≫ fZ)).inv_hom_id_app (𝟙_ S0.Modules))
      (unit (πC ≫ eZ ≫ fZ)).inv_hom_id ((pback πC).mapIso (unit (eZ ≫ fZ))).hom_inv_id
  exact timeChain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6

private theorem unitCommuteChase {C : Type*} [Category C] {A B E F G H I J K : C}
    (ak : A ⟶ B) (aθ : B ⟶ E) (asi : E ⟶ F) (cs : F ⟶ G) (cM : A ⟶ H) (qk : H ⟶ I)
    (qθ : I ⟶ J) (qsi : J ⟶ G) (cθ : B ⟶ I) (ua : E ⟶ K) (uq : J ⟶ K) (as' : F ⟶ E)
    (qs : G ⟶ J) (uqi : K ⟶ J) (hn : ak ≫ cθ = cM ≫ qk) (hθ : aθ ≫ ua = cθ ≫ qθ ≫ uq)
    (hs : as' ≫ ua = cs ≫ qs ≫ uq)
    (h3 : qs ≫ qsi = 𝟙 G) (h4 : uq ≫ uqi = 𝟙 J) (h5 : asi ≫ as' = 𝟙 E) :
    (ak ≫ aθ ≫ asi) ≫ cs = cM ≫ qk ≫ qθ ≫ qsi := by
  have e1 : asi ≫ cs = ua ≫ uqi ≫ qsi := by
    have e2 : ua = asi ≫ cs ≫ qs ≫ uq := by
      rw [← hs, reassoc_of% h5]
    rw [e2]
    simp only [Category.assoc, reassoc_of% h4, h3, Category.comp_id]
  simp only [Category.assoc]
  rw [e1, reassoc_of% hθ, reassoc_of% h4, reassoc_of% hn]

/-- The comparison of the unit identifications along `θ` and `s` commutes with the comparisons of
iterated pullbacks. -/
theorem timeUnit_compare {D Z S0 X : Scheme.{0}} (θ : D ⟶ Z) (s : D ⟶ S0)
    (a q : X ⟶ D) (h : a ≫ θ = q ≫ θ) (h' : a ≫ s = q ≫ s) {M0 : Z.Modules}
    (k : M0 ⟶ 𝟙_ Z.Modules) :
    (pback a).map ((pback θ).map k ≫ (unit θ).hom ≫ (unit s).inv) ≫
        (pc a s).hom.app (𝟙_ S0.Modules) ≫
        (Scheme.Modules.pullbackCongr h').hom.app (𝟙_ S0.Modules) ≫
        (pc q s).inv.app (𝟙_ S0.Modules) =
      ((pc a θ).hom.app M0 ≫ (Scheme.Modules.pullbackCongr h).hom.app M0 ≫
        (pc q θ).inv.app M0) ≫
        (pback q).map ((pback θ).map k ≫ (unit θ).hom ≫ (unit s).inv) := by
  have hθ := unit_compare θ a q h
  have hs' := unit_compare s a q h'
  have hn : (pback a).map ((pback θ).map k) ≫
      ((pc a θ).hom.app (𝟙_ Z.Modules) ≫ (Scheme.Modules.pullbackCongr h).hom.app (𝟙_ Z.Modules) ≫
        (pc q θ).inv.app (𝟙_ Z.Modules)) =
      ((pc a θ).hom.app M0 ≫ (Scheme.Modules.pullbackCongr h).hom.app M0 ≫
        (pc q θ).inv.app M0) ≫ (pback q).map ((pback θ).map k) :=
    (NatTrans.naturality ((pc a θ).hom ≫ (Scheme.Modules.pullbackCongr h).hom ≫
      (pc q θ).inv) k)
  refine (congrArg (· ≫ _) (((pback a).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((pback a).map_comp _ _)))).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (((pback q).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((pback q).map_comp _ _)))).symm
  exact unitCommuteChase _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn hθ hs'
    ((pback q).mapIso (unit s)).hom_inv_id (unit q).hom_inv_id ((pback a).mapIso (unit s)).inv_hom_id

end HodgeAtoms
