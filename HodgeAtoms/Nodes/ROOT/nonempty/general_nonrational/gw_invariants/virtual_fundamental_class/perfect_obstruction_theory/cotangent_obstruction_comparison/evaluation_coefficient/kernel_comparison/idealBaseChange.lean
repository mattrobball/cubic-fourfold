module
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointRange
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
/-!
# The étale kernel of a square-zero thickening
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transport a square of arrows across a natural comparison of functors
and the chosen identifications of the targets. -/
theorem map_arrow_iso_of_square {C D E H : Type*} [Category* C] [Category* D]
    [Category* E] [Category* H] (G : C ⥤ D) (L : D ⥤ H) (K : C ⥤ E) (F : E ⥤ H)
    (e : G ⋙ L ≅ K ⋙ F)
    {X Y : C} {X' Y' : D} {Z : E} {Z' : H}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (a : G.obj X ≅ X') (b : G.obj Y ≅ Y')
    (h : a.hom ≫ f' = G.map f ≫ b.hom) (i : K.obj Y ≅ Z) (j : L.obj Y' ≅ Z') :
    ∃ (c : F.obj (K.obj X) ≅ L.obj X') (d : F.obj Z ≅ Z'),
      c.hom ≫ L.map f' ≫ j.hom = F.map (K.map f ≫ i.hom) ≫ d.hom := by
  refine ⟨e.symm.app X ≪≫ L.mapIso a,
    F.mapIso i.symm ≪≫ e.symm.app Y ≪≫ L.mapIso b ≪≫ j, ?_⟩
  have hn : F.map (K.map f) ≫ e.inv.app Y = e.inv.app X ≫ L.map (G.map f) :=
    e.inv.naturality f
  change (e.inv.app X ≫ L.map a.hom) ≫ L.map f' ≫ j.hom =
    F.map (K.map f ≫ i.hom) ≫ F.map i.inv ≫ e.inv.app Y ≫ L.map b.hom ≫ j.hom
  rw [Category.assoc, ← L.map_comp_assoc, h, L.map_comp, Category.assoc,
    ← F.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc (F.map _), hn, Category.assoc]

/-- Flat pullback of the realized inclusion identifies with the realized
inclusion of the inverse image ideal, with the unit identified by base change. -/
theorem chartIdeal_baseChangeIso {P T : Scheme.{u}} (t : T ⟶ P) [Flat t] (I : P.IdealSheafData) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap t) (SDM P) (SDM T)
    let F := Sheaf.modulePullback.{u+1} _ _ g
    let j := (normalChartEtaleModule P).map I.sheafι ≫ (chartRealizationUnitIso P).hom
    let k := (normalChartEtaleModule T).map (I.comap t).sheafι ≫ (chartRealizationUnitIso T).hom
    ∃ (a : F.obj ((normalChartEtaleModule P).obj I.sheaf) ≅
        (normalChartEtaleModule T).obj (I.comap t).sheaf)
      (b : F.obj (SheafOfModules.unit (ringCatSheaf (EtaleRing P))) ≅
        SheafOfModules.unit (ringCatSheaf (EtaleRing T))),
        a.hom ≫ k = F.map j ≫ b.hom := by
  intro g F j k
  exact map_arrow_iso_of_square (Scheme.Modules.pullback t) (normalChartEtaleModule T)
    (normalChartEtaleModule P) F (normalChartEtaleModulePullbackComparison t)
    I.sheafι (I.comap t).sheafι (asIso (I.pullbackSheafHom t))
    (Scheme.Modules.pullbackObjUnitIso t) (I.pullbackSheafHom_sheafι t)
    (chartRealizationUnitIso P) (chartRealizationUnitIso T)

end HodgeAtoms.Stack
