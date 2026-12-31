module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackId_exists.beta
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackId_exists.monoidal
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackComp_exists.beta
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackComp_exists.monoidal


@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S}











variable [GrpObj G]



variable (S G) {X : StackInGroupoids.{u}}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}


variable (hX : IsDeligneMumford X)
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]

/-- Module pullback along a morphism of Deligne–Mumford stacks. -/
noncomputable def dmModulePullback
    {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) :=
  Sheaf.modulePullback
    (structureSheafCommRing Z.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hZ hY)

/-- Module pullback along the projection `G ×_S X ⟶ X`. -/
noncomputable def projectionModulePullback
    (_action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G
      ⟨X, toBase⟩).X) :=
  dmModulePullback
    (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
    hX hProd

/-- Module pullback along the action `G ×_S X ⟶ X`. -/
noncomputable def actionModulePullback
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G
      ⟨X, toBase⟩).X) :=
  dmModulePullback action.smul hX hProd

/-- Equal stack morphisms induce equal module-pullback functors. -/
@[no_expose] noncomputable def dmModulePullbackCongr
    {Y Z : StackInGroupoids.{u}} {g g' : StackInGroupoids.Hom Y Z}
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (h : g = g') :
    dmModulePullback g hZ hY ≅ dmModulePullback g' hZ hY :=
  eqToIso (congrArg (fun k => dmModulePullback k hZ hY) h)

/-- A module-pullback identity comparison is the canonical one when it is monoidal
and its right-adjoint mate under the pullback–direct-image adjunction has the same
underlying sheaf morphism as the canonical étale ringed-topos identity comparison
`etaleRingedToposIdentityIso`. Because the forgetful functor to sheaves of sets is
faithful and `conjugateIsoEquiv` is a bijection, this characterizes `θ` uniquely. -/
@[no_expose] noncomputable def DmModulePullbackIdSpec
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    (θ : dmModulePullback (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ ≅ 𝟭 _) :
    Prop :=
  let φ := inducedEtaleRingedToposMorphism
    (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ
  let R := structureSheafCommRing Z.toSchPseudofunctor
  letI : (dmModulePullback (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ).Monoidal :=
    Sheaf.modulePullbackMonoidal R R φ
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose (etaleTopology Z.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
  let adj := Sheaf.modulePullbackDirectImageAdjunction R R φ
  NatTrans.IsMonoidal θ.hom ∧
    ∀ M : SheafOfModules.{u + 1} (ringCatSheaf R),
      U.map ((conjugateIsoEquiv adj Adjunction.id θ.symm).hom.app M) =
        (etaleRingedToposIdentityIso Z hZ).toGeometricIso.beta.hom.app (U.obj M)

theorem dmModulePullbackId_exists
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z) :
    ∃ θ : dmModulePullback (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ ≅ 𝟭 _,
      DmModulePullbackIdSpec hZ θ := by
  obtain ⟨θ, hθ⟩ := dmModulePullbackId_exists_beta hZ
  exact ⟨θ, dmModulePullbackId_exists_monoidal hZ θ hθ, hθ⟩

/-- Canonical monoidal identification `id^* ≅ 1`. -/
@[no_expose] noncomputable def dmModulePullbackId
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z) :
    dmModulePullback (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ ≅ 𝟭 _ :=
  (dmModulePullbackId_exists hZ).choose

/-- A composition isomorphism of module pullbacks is the canonical one when it is monoidal
and its right-adjoint mate under the pullback–direct-image adjunctions has the same
underlying sheaf morphism as the canonical étale ringed-topos composition comparison
`etaleRingedToposCompositionIso`. Because the forgetful functor to sheaves of sets is
faithful and `conjugateIsoEquiv` is a bijection, this characterizes `θ` uniquely. -/
@[no_expose] noncomputable def DmModulePullbackCompSpec
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (θ : dmModulePullback g hW hZ ⋙ dmModulePullback f hZ hY ≅
      dmModulePullback (Pseudofunctor.StrongTrans.vcomp f g) hW hY) : Prop :=
  let RW := structureSheafCommRing W.toSchPseudofunctor
  let RZ := structureSheafCommRing Z.toSchPseudofunctor
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let φg := inducedEtaleRingedToposMorphism g hW hZ
  let φf := inducedEtaleRingedToposMorphism f hZ hY
  let φfg := inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.vcomp f g) hW hY
  letI : (dmModulePullback g hW hZ).Monoidal :=
    Sheaf.modulePullbackMonoidal RW RZ φg
  letI : (dmModulePullback f hZ hY).Monoidal :=
    Sheaf.modulePullbackMonoidal RZ RY φf
  letI : (dmModulePullback (Pseudofunctor.StrongTrans.vcomp f g) hW hY).Monoidal :=
    Sheaf.modulePullbackMonoidal RW RY φfg
  let UY := SheafOfModules.toSheaf (ringCatSheaf RY) ⋙
    sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
  let UW := SheafOfModules.toSheaf (ringCatSheaf RW) ⋙
    sheafCompose (etaleTopology W.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
  let adjComp := (Sheaf.modulePullbackDirectImageAdjunction RW RZ φg).comp
    (Sheaf.modulePullbackDirectImageAdjunction RZ RY φf)
  let adjFg := Sheaf.modulePullbackDirectImageAdjunction RW RY φfg
  NatTrans.IsMonoidal θ.hom ∧
    ∀ M : SheafOfModules.{u + 1} (ringCatSheaf RY),
      UW.map ((conjugateIsoEquiv adjFg adjComp θ).hom.app M) =
        (etaleRingedToposCompositionIso g f hW hZ hY).toGeometricIso.beta.hom.app (UY.obj M)

/-- Composition of module pullbacks along composable morphisms of Deligne–Mumford stacks:
the beta form of the composition comparison, stated with the pullback functors folded. -/
@[blueprint "HodgeAtoms.dmModulePullbackComp_exists_beta_spec"]
theorem dmModulePullbackComp_exists_beta_spec
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) :
    ∃ θ : dmModulePullback g hW hZ ⋙ dmModulePullback f hZ hY ≅
        dmModulePullback (Pseudofunctor.StrongTrans.vcomp f g) hW hY,
      ∀ M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)),
        (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology W.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv
            (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing W.toSchPseudofunctor)
              (structureSheafCommRing Y.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.vcomp f g) hW hY))
            ((Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing W.toSchPseudofunctor)
              (structureSheafCommRing Z.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hW hZ)).comp
              (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor)
                (structureSheafCommRing Y.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism f hZ hY))) θ).hom.app M) =
          (etaleRingedToposCompositionIso g f hW hZ hY).toGeometricIso.beta.hom.app
            ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
              sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M) :=
  dmModulePullbackComp_exists_beta_aux
    (inducedEtaleRingedToposMorphism g hW hZ) (inducedEtaleRingedToposMorphism f hZ hY)
    (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.vcomp f g) hW hY)
    (etaleRingedToposCompositionIso g f hW hZ hY)

theorem dmModulePullbackComp_exists
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) :
    ∃ θ : dmModulePullback g hW hZ ⋙ dmModulePullback f hZ hY ≅
        dmModulePullback (Pseudofunctor.StrongTrans.vcomp f g) hW hY,
      DmModulePullbackCompSpec f g hY hZ hW θ := by
  obtain ⟨θ, hθ⟩ := dmModulePullbackComp_exists_beta_spec f g hY hZ hW
  refine ⟨θ, ?_, ?_⟩
  · exact dmModulePullbackComp_exists_monoidal f g hY hZ hW θ hθ
  · intro M
    rw [proof_irrel (@HodgeAtoms.dmModulePullback._proof_1 W),
      proof_irrel (@HodgeAtoms.dmModulePullback._proof_1 Y),
      proof_irrel (@HodgeAtoms.dmModulePullback._proof_1 Z),
      proof_irrel (@HodgeAtoms.dmModulePullback._proof_2 Z),
      proof_irrel (@HodgeAtoms.dmModulePullback._proof_3 Z),
      proof_irrel (@HodgeAtoms.dmModulePullback._proof_2 Y),
      proof_irrel (@HodgeAtoms.dmModulePullback._proof_3 Y)]
    exact hθ M

/-- Canonical monoidal composition isomorphism for pullback on sheaves of modules over the
structure sheaves on the small étale sites: pullback along `g` followed by pullback along `f`
is identified with pullback along `g ∘ f`. -/
@[no_expose] noncomputable def dmModulePullbackComp
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) :
    dmModulePullback g hW hZ ⋙ dmModulePullback f hZ hY ≅
      dmModulePullback (Pseudofunctor.StrongTrans.vcomp f g) hW hY :=
  (dmModulePullbackComp_exists f g hY hZ hW).choose

attribute [irreducible] dmModulePullback

/-- Unit law for one term: transport of `pr^* F ≅ act^* F` along the unit section is the identity. -/
@[no_expose] noncomputable def twoTermUnitLaw
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M) : Prop :=
  (dmModulePullbackId hX).inv.app M ≫
      (dmModulePullbackCongr hX hX action.unitMap_snd.symm).hom.app M ≫
      (dmModulePullbackComp action.unitMap (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd hX).inv.app M ≫
      (dmModulePullback action.unitMap hProd hX).map lin.hom ≫
      (dmModulePullbackComp action.unitMap action.smul hX hProd hX).hom.app M ≫
      (dmModulePullbackCongr hX hX action.one_smul).hom.app M ≫
      (dmModulePullbackId hX).hom.app M
    = 𝟙 M

/-- Multiply-then-act side of the cocycle, including the projection-face comparison. -/
@[no_expose] noncomputable def twoTermCocycleLeft
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M) :
    (dmModulePullback
        (Pseudofunctor.StrongTrans.vcomp action.mulWhisker action.smul) hX hTriple).obj M ⟶
      (dmModulePullback
        (Pseudofunctor.StrongTrans.vcomp action.faceDrop (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩))
          hX hTriple).obj M :=
  let m := action.mulWhisker
  let a := action.smul
  let q := HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩
  let r := action.faceDrop
  let hmq : Pseudofunctor.StrongTrans.vcomp m q = Pseudofunctor.StrongTrans.vcomp r q :=
    action.mulWhisker_snd.trans action.faceDrop_snd.symm
  (dmModulePullbackComp m a hTriple hProd hX).inv.app M ≫
    (dmModulePullback m hProd hTriple).map lin.inv ≫
    (dmModulePullbackComp m q hTriple hProd hX).hom.app M ≫
    (dmModulePullbackCongr hX hTriple hmq).hom.app M

/-- Multiplied action through the first action face, stopping before `b ≫ pr = r ≫ act`. -/
@[no_expose] noncomputable def twoTermCocycleToBq
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M) :
    (dmModulePullback
        (Pseudofunctor.StrongTrans.vcomp action.mulWhisker action.smul) hX hTriple).obj M ⟶
      (dmModulePullback
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker)
          (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)) hX hTriple).obj M :=
  let a := action.smul
  let q := HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩
  let b := Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker
  (dmModulePullbackCongr hX hTriple action.mul_smul).hom.app M ≫
    (dmModulePullbackComp b a hTriple hProd hX).inv.app M ≫
    (dmModulePullback b hProd hTriple).map lin.inv ≫
    (dmModulePullbackComp b q hTriple hProd hX).hom.app M

/-- Second action face through to the forgotten-outer-factor projection. -/
@[no_expose] noncomputable def twoTermCocycleFromRa
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M) :
    (dmModulePullback
        (Pseudofunctor.StrongTrans.vcomp action.faceDrop action.smul) hX hTriple).obj M ⟶
      (dmModulePullback
        (Pseudofunctor.StrongTrans.vcomp action.faceDrop (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩))
          hX hTriple).obj M :=
  let a := action.smul
  let q := HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩
  let r := action.faceDrop
  (dmModulePullbackComp r a hTriple hProd hX).inv.app M ≫
    (dmModulePullback r hProd hTriple).map lin.inv ≫
    (dmModulePullbackComp r q hTriple hProd hX).hom.app M

/-- Cocycle for one term on `(G ×_S G) ×_S X`. -/
@[no_expose] noncomputable def twoTermCocycleLaw
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M) : Prop :=
  twoTermCocycleLeft S G hX action hProd hTriple lin =
    twoTermCocycleToBq S G hX action hProd hTriple lin ≫
      (dmModulePullbackCongr hX hTriple (equivariantLinearization_hbq S G action)).hom.app M ≫
      twoTermCocycleFromRa S G hX action hProd hTriple lin

end HodgeAtoms
