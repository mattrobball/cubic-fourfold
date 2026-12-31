module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_chart_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_section_iso_glue
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.normalModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_cone_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_cone_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_cone_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_descent
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Ground" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The two presentations of the cone give a unique comparison of the pulled-back
normal modules on each common affine chart, tested on the universal cone point. -/
theorem exists_nodalChartTest
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient other : GWSmoothingAmbient π)
    (e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc))
    (hC : IsSeparatedDMFiniteType C)
    {hZ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct ambient.toTotal ambient.inc)}
    {hZ' : IsSeparatedDMFiniteType (StackOver.twoFibreProduct other.toTotal other.inc)}
    (G : RefinedGysinGeometry ambient.inc ambient.toTotal 2 hZ)
    (G' : RefinedGysinGeometry other.inc other.toTotal 2 hZ')
    (sq : IsTwoCartesian e.left (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left
      (StackOver.twoFibreProductFst other.toTotal other.inc).left (𝟙 C.toOver : StackOver.Hom C C).left)
    (m : StackOver.Hom G.deformation.total G'.deformation.total)
    (c : StackOver.Hom (G.deformation.zero.toStackOver G.deformation.total)
      (G'.deformation.zero.toStackOver G'.deformation.total))
    (hm : m.left.vcomp G'.deformation.parameter = G.deformation.parameter)
    (hproj : IsTwoCartesian m.left G.deformation.projection.left G'.deformation.projection.left
      (𝟙 C.toOver : StackOver.Hom C C).left)
    (hc : IsTwoCartesian c.left (G.deformation.zero.inclusionOver G.deformation.total).left
      (G'.deformation.zero.inclusionOver G'.deformation.total).left m.left)
    (η : map G.embed.left ⋙ map G.bundle.proj ⋙ map e.left ≅
      map c.left ⋙ map G'.embed.left ⋙ map G'.bundle.proj)
    (hη : ∀ x, (η.hom.app x).base = 𝟙 _)
    {T_Y : Over Ground} (t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total)
    (htY_et : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
    {U_Y : Scheme.{0}} (i_Y : U_Y ⟶ T_Y.left) [AlgebraicGeometry.IsClosedImmersion i_Y]
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X)
    (hsqY : IsTwoCartesian j_Y (schemeStackMap i_Y) ambient.inc.left t_Y.left)
    {T_Y' : Over Ground} (t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total)
    (htY'_et : IsRepresentableWith (HoldsViaSome @Etale) t_Y'.left)
    {U_Y' : Scheme.{0}} (i_Y' : U_Y' ⟶ T_Y'.left) [AlgebraicGeometry.IsClosedImmersion i_Y']
    (j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X)
    (hsqY' : IsTwoCartesian j_Y' (schemeStackMap i_Y') other.inc.left t_Y'.left)
    (A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y') :
    let u := schemePointObject A.j
    let E := G.normalModule
    let E' := G'.normalModule
    let K := (G.deformation.zero.toStackOver G.deformation.total).X
    ∃ (y : K.toSchPseudofunctor.CoGrothendieck)
      (l : (map G.bundle.proj).obj ((map G.embed.left).obj y) ⟶ u)
      (ψ : E.pullback u ≅ E'.pullback ((map e.left).obj u)),
      (∀ (z : K.toSchPseudofunctor.CoGrothendieck)
        (g : (map G.bundle.proj).obj ((map G.embed.left).obj z) ⟶ u),
        ∃ f : z ⟶ y, (map G.bundle.proj).map ((map G.embed.left).map f) ≫ l = g) ∧
      (let t := (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        (η.hom.app y).op (G'.bundle.universal.1 (op ((map G'.embed.left).obj ((map c.left).obj y))))
       chartSectionTransfer e.left E E' l ψ.hom (G.bundle.universal.1 (op ((map G.embed.left).obj y))) = t ∧
       ∀ φ : E.pullback u ⟶ E'.pullback ((map e.left).obj u),
         chartSectionTransfer e.left E E' l φ (G.bundle.universal.1 (op ((map G.embed.left).obj y))) = t →
           φ = ψ.hom) := by
  intro u E E' K
  let i : A.U ⟶ A.V.left := A.arrow.base
  let : AlgebraicGeometry.IsClosedImmersion i := A.closed
  let : A.V.left.Over (Spec (.of A.R)) := OverClass.ofHom A.toSpecR
  have sqZ' : IsTwoCartesian (A.j.vcomp e.left) (schemeStackMap i)
      (StackOver.twoFibreProductFst other.toTotal other.inc).left A.t.left :=
    isTwoCartesian_of_iso_bottom (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) A.t.left)
      (isTwoCartesian_paste_left sq A.sqZ rfl rfl)
  obtain ⟨s,b,a,hs,hb,hp,ha,hinc,r,hr,q,hmap⟩ :=
    G.exists_nodalConeChart ambient.regular T_Y t_Y htY_et U_Y i_Y j_Y hsqY A.V A.t A.tEtale
      A.U i A.j A.sqZ A.r A.h A.sqY A.compatT A.compatU (R := A.R) A.nodal A.ker_eq
  obtain ⟨s',b',a',hs',hb',hp',_,hinc',r',hr',q',hmap'⟩ :=
    G'.exists_nodalConeChart other.regular T_Y' t_Y' htY'_et U_Y' i_Y' j_Y' hsqY' A.V A.t A.tEtale
      A.U i (A.j.vcomp e.left) sqZ' A.r' A.h' A.sqY' A.compatT' A.compatU' (R := A.R) A.nodal A.ker_eq
  obtain ⟨γ⟩ := G.deformation.coneChart_iso G'.deformation hC m c hm hproj hc i A.V.hom
    A.t.left s s' hs hs' b b' hb hb' hp hp' a a' hinc hinc'
  obtain ⟨χ⟩ := G.embedOverCentre
  obtain ⟨l,hl,lift⟩ := exists_coneChart_lift G.embed.left G.bundle.proj
    G.deformation.zeroProjection.left χ ha
  let y := schemePointObject a
  let y' := schemePointObject a'
  let T := (Over.mk i.normalConeToBase).left
  let pt : (schemeStack T).toSchPseudofunctor.CoGrothendieck := ⟨T, ⟨⟨𝟙 T⟩⟩⟩
  let δ : (map c.left).obj y ≅ y' := (coGrothendieckMapIso γ).app pt
  have hδ : δ.hom.base = 𝟙 T := by
    change ((coGrothendieckMapIso γ).hom.app pt).base = _
    rw [coGrothendieckMapIso_hom_app]
    rfl
  let θ := (η.app y) ≪≫ (map G'.bundle.proj).mapIso ((map G'.embed.left).mapIso δ)
  have hθ : θ.hom.base = 𝟙 T := by
    change (η.hom.app y).base ≫ δ.hom.base = 𝟙 T
    erw [hη, hδ, Category.id_comp]
  obtain ⟨ψ,hψ,huniq⟩ := exists_unique_chartIso_of_vertical_comparison
    (W := StackOver.twoFibreProduct ambient.toTotal ambient.inc)
    (W' := StackOver.twoFibreProduct other.toTotal other.inc)
    (u := u) (P := A.V.left) (yf := ((map G.embed.left).obj y).fiber)
    (y'f := ((map G'.embed.left).obj y').fiber)
    hZ.2.1 hZ'.2.1 e.left G.bundle G'.bundle i r hr r' hr' l hl θ hθ q q' hmap hmap'
  let F := E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hright : F.map θ.hom.op (G'.bundle.universal.1 (op ((map G'.embed.left).obj y'))) =
      F.map (η.hom.app y).op (G'.bundle.universal.1 (op ((map G'.embed.left).obj ((map c.left).obj y)))) := by
    change F.map ((η.hom.app y) ≫ (map G'.bundle.proj).map ((map G'.embed.left).map δ.hom)).op _ = _
    erw [op_comp, CategoryTheory.Functor.map_comp]
    exact congrArg (F.map (η.hom.app y).op) (G'.bundle.universal.2 ((map G'.embed.left).map δ.hom).op)
  exact ⟨y,l,ψ,lift,hψ.trans hright,fun φ h => huniq φ (h.trans hright.symm)⟩

end HodgeAtoms.Stack
