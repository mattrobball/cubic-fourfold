module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_unit.paste

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false

/-- For a common section of two maps, an isomorphism whose pullback along the section is the
identity has an inverse compatible with the two section comparisons. -/
theorem moduleUnit_of_pullbackHom {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {p a : StackInGroupoids.Hom Y X} {d : StackInGroupoids.Hom X Y}
    (hp : d.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (ha : d.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (l : (dmModulePullback p hX hY).obj M ≅ (dmModulePullback a hX hY).obj M)
    (h : HEq (dmModulePullbackHom d hX hY hX l.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj M))) :
    (dmModulePullback d hY hX).map l.inv ≫
        (dmModulePullbackComp d p hX hY hX).hom.app M ≫
        (dmModulePullbackCongr hX hX hp).hom.app M ≫ (dmModulePullbackId hX).hom.app M =
      (dmModulePullbackComp d a hX hY hX).hom.app M ≫
        (dmModulePullbackCongr hX hX ha).hom.app M ≫ (dmModulePullbackId hX).hom.app M :=
  cochainUnitInverse (dmModulePullbackId hX) (dmModulePullbackComp d p hX hY hX)
    (dmModulePullbackComp d a hX hY hX) M (dmModulePullbackCongr hX hX hp)
    (dmModulePullbackCongr hX hX ha) _ _ (dmModulePullbackCongr_def hX hX hp)
    (dmModulePullbackCongr_def hX hX ha) ((dmModulePullback d hY hX).map l.hom)
    ((dmModulePullback d hY hX).map l.inv) ((dmModulePullback d hY hX).mapIso l).inv_hom_id
    (dmModulePullbackHom d hX hY hX l.hom) (dmModulePullbackHom_def d hX hY hX l.hom) h

/-- The unit law of a linearization, solved for its inverse. -/
theorem moduleInverseUnitEquation {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).obj M ≅
        (dmModulePullback a.smul hX hG).obj M)
    (hu : twoTermUnitLaw S G hX a hG l) :
    (dmModulePullback a.unitMap hG hX).map l.inv ≫
        (dmModulePullbackComp a.unitMap (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
          hX hG hX).hom.app M ≫
        (dmModulePullbackCongr hX hX a.unitMap_snd).hom.app M ≫
        (dmModulePullbackId hX).hom.app M =
      (dmModulePullbackComp a.unitMap a.smul hX hG hX).hom.app M ≫
        (dmModulePullbackCongr hX hX a.one_smul).hom.app M ≫
        (dmModulePullbackId hX).hom.app M :=
  moduleUnit_of_pullbackHom hX hG a.unitMap_snd a.one_smul l
    (twoTermUnitLaw_pullbackHom hX a hG l hu)

end HodgeAtoms
