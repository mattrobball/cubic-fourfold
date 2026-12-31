module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.cells
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso_comp
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
set_option quotPrecheck false in
local notation "Ω[" p ", " b ", " x "]" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p b x).structureMap).1

section general
variable {F X F' X' : StackInGroupoids.{u}}

/-- Changing the base side of a square by a two-isomorphism changes the induced map by the
comparison of the two pullbacks. -/
theorem squarePullbackMap_whiskerRight (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    {g₁ g₂ : StackInGroupoids.Hom F' F} (κ : Cell(F', F; g₁, g₂))
    (i' : StackInGroupoids.Hom F' X') (c : Cell(F', X; g₂.vcomp i, i'.vcomp f))
    {M : Mod(X)} {N : Mod(X')} (φ : (dmModulePullback f hX hX').obj M ⟶ N) :
    (etalePullbackTwoIso hF hF' κ).hom.app ((dmModulePullback i hX hF).obj M) ≫
        squarePullbackMap hF hX hF' hX' i f g₂ i' c φ =
      squarePullbackMap hF hX hF' hX' i f g₁ i'
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) κ i ≪≫ c) φ := by
  have h := dmModulePullbackComp_inv_whiskerRight hX hF hF' i κ M
  have h' : (etalePullbackTwoIso hF hF' κ).hom.app ((dmModulePullback i hX hF).obj M) ≫
      (dmModulePullbackComp g₂ i hF' hF hX).hom.app M =
      (dmModulePullbackComp g₁ i hF' hF hX).hom.app M ≫
      (etalePullbackTwoIso hX hF'
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) κ i)).hom.app M := by
    have e₁ := Iso.hom_inv_id_app (dmModulePullbackComp g₁ i hF' hF hX) M
    have e₂ := Iso.inv_hom_id_app (dmModulePullbackComp g₂ i hF' hF hX) M
    have h1 := congrArg (fun k => (dmModulePullbackComp g₁ i hF' hF hX).hom.app M ≫ k ≫
      (dmModulePullbackComp g₂ i hF' hF hX).hom.app M) h
    simp only [Category.assoc] at h1
    rw [e₂, reassoc_of% e₁] at h1
    exact h1.symm.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  rw [squarePullbackMap_def, squarePullbackMap_def, etalePullbackTwoIso_trans, Iso.trans_hom,
    NatTrans.comp_app, ← Category.assoc, h', Category.assoc, Category.assoc]

/-- Two adjacent squares whose pasting agrees with a third square give the same map on
pullbacks: the prism law for the maps induced around squares. -/
theorem squarePullbackMap_prism {F'' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hF'' : IsDeligneMumford F'')
    (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'') (g₀ : StackInGroupoids.Hom F'' F)
    (f₀ : StackInGroupoids.Hom X'' X)
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) (c' : Cell(F'', X'; g'.vcomp i', i''.vcomp f'))
    (c₀ : Cell(F'', X; g₀.vcomp i, i''.vcomp f₀))
    (κ : Cell(F'', F; g'.vcomp g, g₀)) (η : Cell(X'', X; f₀, f'.vcomp f))
    (h : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) κ i ≪≫ c₀ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η = pasteSquareCells c c')
    {M : Mod(X)} {N : Mod(X')} {P : Mod(X'')}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N) (ψ : (dmModulePullback f' hX' hX'').obj N ⟶ P)
    (φ₀ : (dmModulePullback f₀ hX hX'').obj M ⟶ P)
    (hφ : φ₀ = (etalePullbackTwoIso hX hX'' η).hom.app M ≫
      (dmModulePullbackComp f' f hX'' hX' hX).inv.app M ≫
        (dmModulePullback f' hX' hX'').map φ ≫ ψ) :
    (dmModulePullbackComp g' g hF'' hF' hF).hom.app ((dmModulePullback i hX hF).obj M) ≫
      (etalePullbackTwoIso hF hF'' κ).hom.app ((dmModulePullback i hX hF).obj M) ≫
        squarePullbackMap hF hX hF'' hX'' i f₀ g₀ i'' c₀ φ₀ =
      (dmModulePullback g' hF' hF'').map (squarePullbackMap hF hX hF' hX' i f g i' c φ) ≫
        squarePullbackMap hF' hX' hF'' hX'' i' f' g' i'' c' ψ := by
  have e := Iso.hom_inv_id_app (dmModulePullbackComp g' g hF'' hF' hF)
    ((dmModulePullback i hX hF).obj M)
  rw [hφ, squarePullbackMap_whiskerLeft, squarePullbackMap_whiskerRight, h,
    ← squarePullbackMap_paste hF hX hF' hX' hF'' hX'' i f g i' f' g' i'' c c' φ ψ,
    reassoc_of% e]

/-- The cancellation of composition cells used to paste the comparisons of marked points. -/
private theorem mark_chain {H : Type*} [Category* H] {P Q Q' R P' E E' E'' G K K' : H}
    (k : P ≅ Q) (a₁ : Q ≅ Q') (nw : Q' ≅ R) (nz : P ≅ P') (is : P' ≅ R)
    (im : P' ≅ E) (wa : E ≅ E') (a₂ : E'' ≅ E') (e₁ : E'' ≅ G) (wm : R ≅ K') (a₃ : K ≅ K')
    (e₂ : K ≅ G) (e₃ : K ≅ E'')
    (hn : k ≪≫ a₁ ≪≫ nw = nz ≪≫ is)
    (hc : im ≪≫ wa ≪≫ a₂.symm ≪≫ e₁ = is ≪≫ wm ≪≫ a₃.symm ≪≫ e₂) (he : e₃ ≪≫ e₁ = e₂) :
    k.symm ≪≫ (nz ≪≫ im) ≪≫ wa = a₁ ≪≫ (nw ≪≫ wm) ≪≫ a₃.symm ≪≫ e₃ ≪≫ a₂ := by
  subst he
  have h1 : im ≪≫ wa = is ≪≫ wm ≪≫ a₃.symm ≪≫ e₃ ≪≫ a₂ := by
    have := congrArg (fun j => j ≪≫ e₁.symm ≪≫ a₂) hc
    simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.symm_self_id_assoc,
      Iso.symm_self_id, Iso.trans_refl] using this
  rw [Iso.trans_assoc, h1, ← Iso.trans_assoc nz, ← hn]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- Whiskering an equality of maps is the equality of the composites. -/
private theorem whiskerRightIso_eqToIso {B : Type*} [Bicategory B] {a b c : B} {f f' : a ⟶ b}
    (hf : f = f') (q : b ⟶ c) :
    Bicategory.whiskerRightIso (eqToIso hf) q = eqToIso (congrArg (fun f => f ≫ q) hf) := by
  subst hf
  apply Iso.ext
  exact Bicategory.id_whiskerRight f q

end general

/-- Equal arrows of test points have the same comparison, up to the equality of the maps. -/
private theorem projectiveBundlePointIso_congr {Y : StackInGroupoids.{u}}
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} {b b' : x' ⟶ x} (hb : b = b') :
    projectiveBundlePointIso b =
      (projectiveBundlePointIso b' ≪≫
        eqToIso (congrArg
          (fun φ : Pseudofunctor.StrongTrans (schemeStack x'.base).toSchPseudofunctor
              (schemeStack x.base).toSchPseudofunctor => φ.vcomp (projectiveBundlePoint x))
          (congrArg (fun k : x' ⟶ x => S[k.base]) hb.symm)) :
        (show (schemeStack x'.base).toSchPseudofunctor ⟶ Y.toSchPseudofunctor
            from projectiveBundlePoint x') ≅
          (schemeStackMap b.base).vcomp (projectiveBundlePoint x)) := by
  subst hb
  exact (Iso.trans_refl _).symm

variable {X U : StackInGroupoids.{u}} (σ : StackInGroupoids.Hom X U)

/-- The two-cell comparing the restriction of a marked section to a test point with the map
classified by a point of the total space, along an arrow between the two points. -/
def pointMarkCell {z : X.toSchPseudofunctor.CoGrothendieck}
    {v : U.toSchPseudofunctor.CoGrothendieck}
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v) :
    Cell(schemeStack z.base, U; (projectiveBundlePoint z).vcomp σ,
      (schemeStackMap μ.base).vcomp (projectiveBundlePoint v)) :=
  pointMapCell σ z ≪≫ projectiveBundlePointIso μ

/-- The two-cells of the marked sections are compatible with a square of arrows. -/
theorem pointMarkCell_paste {z w : X.toSchPseudofunctor.CoGrothendieck}
    {v v' : U.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ w)
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v)
    (μ' : (Pseudofunctor.CoGrothendieck.map σ).obj w ⟶ v') (a : v ⟶ v')
    (h : μ ≫ a = (Pseudofunctor.CoGrothendieck.map σ).map t ≫ μ')
    (hs : (S[t.base]).vcomp (S[μ'.base]) = (S[μ.base]).vcomp (S[a.base])) :
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (projectiveBundlePointIso t).symm σ ≪≫
        pointMarkCell σ μ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (S[μ.base])
          (projectiveBundlePointIso a) =
      pasteSquareCells (pointMarkCell σ μ') (eqToIso hs) := by
  have hn := pointMapCell_natural σ t
  have hc := (projectiveBundlePointIso_comp μ a)
  have hc' := (projectiveBundlePointIso_comp ((Pseudofunctor.CoGrothendieck.map σ).map t) μ')
  have hh := (hc.symm.trans (projectiveBundlePointIso_congr h)).trans (congrArg (· ≪≫ _) hc')
  have hw := whiskerRightIso_eqToIso (B := SchPseudofunctor.{u}) hs (projectiveBundlePoint v')
  have hl : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (S[t.base])
        (pointMarkCell σ μ') =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (S[t.base]) (pointMapCell σ w) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (S[t.base])
          (projectiveBundlePointIso μ') := by
    apply Iso.ext
    exact Bicategory.whiskerLeft_comp (B := SchPseudofunctor.{u}) _ _ _
  unfold pasteSquareCells
  rw [hl, hw]
  simp only [Iso.trans_assoc] at hh
  refine mark_chain _ _ _ _ _ _ _ _ _ _ _ _ _ hn hh ?_
  simp only [eqToIso_trans]

variable (hX : IsDeligneMumford X) (hU : IsDeligneMumford U) (π : StackInGroupoids.Hom U X)

/-- The map from the restriction of the universal differentials at a test point to the
differentials of a chart along its section. -/
def pointSectionMap {z : X.toSchPseudofunctor.CoGrothendieck}
    {v : U.toSchPseudofunctor.CoGrothendieck}
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v) (p : v.base ⟶ z.base)
    (d : (dmModulePullback (projectiveBundlePoint v) hU (D[v.base])).obj Ω[π, hX, hU] ⟶
      Ω[S[p], D[z.base], D[v.base]]) :
    (dmModulePullback (projectiveBundlePoint z) hX (D[z.base])).obj
        ((dmModulePullback σ hU hX).obj Ω[π, hX, hU]) ⟶
      (dmModulePullback (S[μ.base]) (D[v.base]) (D[z.base])).obj
        Ω[S[p], D[z.base], D[v.base]] :=
  squarePullbackMap hX hU (D[z.base]) (D[v.base]) σ (projectiveBundlePoint v)
    (projectiveBundlePoint z) (S[μ.base]) (pointMarkCell σ μ) d

theorem pointSectionMap_def {z : X.toSchPseudofunctor.CoGrothendieck}
    {v : U.toSchPseudofunctor.CoGrothendieck}
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v) (p : v.base ⟶ z.base)
    (d : (dmModulePullback (projectiveBundlePoint v) hU (D[v.base])).obj Ω[π, hX, hU] ⟶
      Ω[S[p], D[z.base], D[v.base]]) :
    pointSectionMap σ hX hU π μ p d =
      squarePullbackMap hX hU (D[z.base]) (D[v.base]) σ (projectiveBundlePoint v)
        (projectiveBundlePoint z) (S[μ.base]) (pointMarkCell σ μ) d := by
  rfl

/-- The section maps at two test points are intertwined by the differential of the map of charts. -/
theorem pointSectionMap_natural {z w : X.toSchPseudofunctor.CoGrothendieck}
    {v v' : U.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ w)
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v)
    (μ' : (Pseudofunctor.CoGrothendieck.map σ).obj w ⟶ v') (a : v ⟶ v')
    (h : μ ≫ a = (Pseudofunctor.CoGrothendieck.map σ).map t ≫ μ')
    (hs : (S[t.base]).vcomp (S[μ'.base]) = (S[μ.base]).vcomp (S[a.base]))
    (p : v.base ⟶ z.base) (p' : v'.base ⟶ w.base)
    (cell : Cell(schemeStack v.base, X; (projectiveBundlePoint v).vcomp π,
      (S[p]).vcomp (projectiveBundlePoint z)))
    {d d' dφ}
    (hd : DmRelativeDifferentialOnSections hX hU (D[z.base]) (D[v.base]) π (S[p])
      (projectiveBundlePoint v) d)
    (hd' : DmRelativeDifferentialOnSections hX hU (D[w.base]) (D[v'.base]) π (S[p'])
      (projectiveBundlePoint v') d')
    (hdφ : DmRelativeDifferentialOnSections (D[w.base]) (D[v'.base]) (D[z.base]) (D[v.base])
      (S[p']) (S[p]) (S[a.base]) dφ) :
    (dmModulePullbackComp (S[t.base]) (projectiveBundlePoint w) (D[z.base]) (D[w.base]) hX).hom.app
        ((dmModulePullback σ hU hX).obj Ω[π, hX, hU]) ≫
      (etalePullbackTwoIso hX (D[z.base]) (projectiveBundlePointIso t).symm).hom.app
        ((dmModulePullback σ hU hX).obj Ω[π, hX, hU]) ≫
      pointSectionMap σ hX hU π μ p d =
    (dmModulePullback (S[t.base]) (D[w.base]) (D[z.base])).map
        (pointSectionMap σ hX hU π μ' p' d') ≫
      squarePullbackMap (D[w.base]) (D[v'.base]) (D[z.base]) (D[v.base]) (S[μ'.base]) (S[a.base])
        (S[t.base]) (S[μ.base]) (eqToIso hs) dφ := by
  have hd2 := dmRelativeDifferentialOnSections_twoIso hX hU (D[z.base]) (D[v.base]) π (S[p])
    (projectiveBundlePointIso a) _
    (dmRelativeDifferentialChainRule (D[z.base]) (D[w.base]) hX (D[v.base]) (D[v'.base]) hU
      (S[p]) (S[p']) π (S[a.base]) (projectiveBundlePoint v') hdφ hd')
  have hu := (dmRelativeDifferentialOnSquare hX hU (D[z.base]) (D[v.base]) π (S[p])
    (projectiveBundlePoint v) (projectiveBundlePoint z) cell).unique hd hd2
  exact squarePullbackMap_prism hX hU (D[w.base]) (D[v'.base]) (D[z.base]) (D[v.base])
    σ (projectiveBundlePoint v') (projectiveBundlePoint w) (S[μ'.base]) (S[a.base]) (S[t.base])
    (S[μ.base]) (projectiveBundlePoint z) (projectiveBundlePoint v) (pointMarkCell σ μ')
    (eqToIso hs) (pointMarkCell σ μ) (projectiveBundlePointIso t).symm (projectiveBundlePointIso a)
    (pointMarkCell_paste σ t μ μ' a h hs) d' dφ d hu

end HodgeAtoms.Stack
