module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.cell_pullback

import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_chart_map_ext

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


theorem affine_etale_cell {F Q P Z : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom F Q} {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z}
    (hZ : IsDeligneMumford Z) (hj : Stack.IsClosedImmersion j)
    (cell : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (N : StackFiniteLocallyFreeModule Q)
    {Q₁ : StackConormalSurjection j
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N))}
    {Q₂ : StackConormalSurjection j
      (stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_pullback t N))}
    (test : ∀ (D : ClosedBaseChangeChart j) (_ : IsAffine D.T)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) D.t)
      (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
    (sq : IsPullback D.immersion
      (show D.u.base ⟶ D.u.base from (squareCellComponent p₁ t p₂ t cell D.u).base) (𝟙 D.T)
      D.immersion),
    Q₁.map D hD =
      (dualPullbackIsoOfIso (show D.u.base ⟶ D.u.base from
          (squareCellComponent p₁ t p₂ t cell D.u).base)
          (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₂).obj D.u)))
          (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u)))
          (stackFiniteLocallyFree_trans N (squareCellComponent p₁ t p₂ t cell D.u))).inv ≫
        (Scheme.Modules.pullback (show D.u.base ⟶ D.u.base from
          (squareCellComponent p₁ t p₂ t cell D.u).base)).map (Q₂.map D hD) ≫
          conormalCartesianMap sq)
    (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
    (sq : IsPullback D.immersion
      (show D.u.base ⟶ D.u.base from (squareCellComponent p₁ t p₂ t cell D.u).base) (𝟙 D.T)
      D.immersion) :
    Q₁.map D hD =
      (dualPullbackIsoOfIso (show D.u.base ⟶ D.u.base from
          (squareCellComponent p₁ t p₂ t cell D.u).base)
          (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₂).obj D.u)))
          (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u)))
          (stackFiniteLocallyFree_trans N (squareCellComponent p₁ t p₂ t cell D.u))).inv ≫
        (Scheme.Modules.pullback (show D.u.base ⟶ D.u.base from
          (squareCellComponent p₁ t p₂ t cell D.u).base)).map (Q₂.map D hD) ≫
          conormalCartesianMap sq := by
  let M := stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N)
  have selfSq : ∀ A : ClosedBaseChangeChart j, IsPullback A.immersion
      (show A.u.base ⟶ A.u.base from (squareCellComponent p₁ t p₂ t cell A.u).base)
      (𝟙 A.T) A.immersion := by
    intro A
    rw [squareCellComponent_base]
    exact IsPullback.id_vert _
  let rhs : ∀ A : ClosedBaseChangeChart j, IsRepresentableWith (HoldsViaSome @Smooth) A.t →
      ((M.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj) := fun (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t) =>
      (dualPullbackIsoOfIso (show D.u.base ⟶ D.u.base from
          (squareCellComponent p₁ t p₂ t cell D.u).base)
          (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₂).obj D.u)))
          (N.pullback ((Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u)))
          (stackFiniteLocallyFree_trans N (squareCellComponent p₁ t p₂ t cell D.u))).inv ≫
        (Scheme.Modules.pullback (show D.u.base ⟶ D.u.base from
          (squareCellComponent p₁ t p₂ t cell D.u).base)).map (Q₂.map D hD) ≫
          conormalCartesianMap (selfSq D)
  have nat : ∀ (B A : ClosedBaseChangeChart j)
      (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : B.u ⟶ A.u) (b : schemePointObject B.t ⟶ schemePointObject A.t),
      (CoGrothendieck.map j).map a ≫ A.arrow = B.arrow ≫ b →
      ∀ s : IsPullback B.immersion a.base b.base A.immersion,
      (Scheme.Modules.pullback a.base).map (rhs A hA) ≫ conormalCartesianMap s =
        (dualPullbackIsoOfIso a.base (M.pullback A.u) (M.pullback B.u)
          (stackFiniteLocallyFree_trans M a)).hom ≫ rhs B hB := by
    intro B A hB hA a b h s
    symm
    apply (Iso.eq_inv_comp _).mp
    have hn := (Iso.eq_inv_comp _).mpr (Q₂.naturality B A hB hA a b h s).symm
    refine Eq.trans ?_ (cell_pullback_comm cell N a s (selfSq A) (selfSq B) (Q₂.map A hA)).symm
    unfold rhs
    rw [hn]
  exact conormal_chart_map_ext hZ hj M Q₁ rhs nat
    (fun A ha ht hA => test A ha ht hA (selfSq A)) D hD

end HodgeAtoms
