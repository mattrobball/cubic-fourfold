module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.label_vertical.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (ι map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Cones
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {D : Type 1} [Category.{1} D] {K : GrothendieckTopology D}
    {O : Sheaf K CommRingCat.{1}} {Y : D}
    [(K.over Y).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2}}
    (L : StructureSheafLinearPicardStack K O P)
    {N : SheafOfModules.{1} (ringCatSheaf (O.over Y))}
    {x : ∀ U : Over Y, N.val.obj (op U) → (P.over Y).obj ⟨op U⟩}
    {res : ∀ {U V : Over Y} (f : V ⟶ U) (b : N.val.obj (op U)) (b' : N.val.obj (op V)),
      b' = N.val.map f.op b → (x V b' ⟶ ((P.over Y).map f.op.toLoc).toFunctor.obj (x U b))}
    (A : ChartScalarFamily (chartPicardRestrictedLinear Y P L) N x @res)
    {S W C : Scheme.{0}} {p : C ⟶ W} {sU : W ⟶ S}
    (src : PointedContractingA1Action (schemeStack W) (schemeStack C)
      (schemeStackMap p) (schemeStackMap sU))
    (V : (schemeStack C).toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (c : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
          Γ(w.base, ⊤) → O.obj.obj (op (V.obj w).base))

variable
    (cmp : ∀ (w : (schemeStack C).toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      let y := V.obj w
      V.obj ⟨w.base, (src.m w.base t).obj w.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (c w t)).obj y.fiber⟩)
    (origin : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
      let y := V.obj w
      V.obj ((map src.zeroSection).obj ((map (schemeStackMap p)).obj w)) ≅
        ⟨y.base, (L.monoidal y.base).tensorUnit⟩)

/-- The vertical labelled comparison on every test implies the global unit equation. -/
theorem chartLabelUnitFromFibres
    (h : ∀ w, ∃ (U : Over Y) (b : N.val.obj (op U)) (s : (O.over Y).obj.obj (op U)),
      s = 1 ∧ V.obj w = (coGrothendieckPrecomp (Over.forget Y) P).obj
        (⟨U, x U b⟩ : (P.over Y).CoGrothendieck) ∧
      HEq (c w 1) s ∧
      HEq (cmp w 1).hom ((coGrothendieckPrecomp (Over.forget Y) P).map
        ((ι (P.over Y) U).map (A.scale U s b _ rfl).inv))) :
    CotangentLocal.normalScalarOneEquation src L V c cmp := by
  intro w
  obtain ⟨U,b,s,hs,hy,hr,hg⟩ := h w
  exact chartLabelVerticalOne L A U b s hs _ _ hy _ hr _
    (chartLabelTestDiscrete V ((src.unitIso w.base).hom.app w.fiber)) _ hg

/-- The vertical labelled comparison on every test implies the global zero equation. -/
theorem chartLabelZeroFromFibres
    (h : ∀ w, ∃ (U : Over Y) (b : N.val.obj (op U)) (s : (O.over Y).obj.obj (op U)),
      s = 0 ∧ V.obj w = (coGrothendieckPrecomp (Over.forget Y) P).obj
        (⟨U, x U b⟩ : (P.over Y).CoGrothendieck) ∧
      HEq (c w 0) s ∧
      HEq (cmp w 0).hom ((coGrothendieckPrecomp (Over.forget Y) P).map
        ((ι (P.over Y) U).map (A.scale U s b _ rfl).inv)) ∧
      V.obj ⟨w.base, (src.m w.base 0).obj w.fiber⟩ =
        (coGrothendieckPrecomp (Over.forget Y) P).obj
          (⟨U, x U 0⟩ : (P.over Y).CoGrothendieck) ∧
      HEq (origin w).hom ((coGrothendieckPrecomp (Over.forget Y) P).map
        ((ι (P.over Y) U).map (A.origin U).hom))) :
    CotangentLocal.normalScalarZeroEquation src L V c cmp origin := by
  intro w
  obtain ⟨U,b,s,hs,hy,hr,hg,hz,ho⟩ := h w
  exact chartLabelVerticalZero L A U b s hs _ _ _ hy hz _ hr _
    (chartLabelTestDiscrete V ((src.zeroIso w.base).hom.app w.fiber)) _ hg _ ho

end HodgeAtoms.Stack
