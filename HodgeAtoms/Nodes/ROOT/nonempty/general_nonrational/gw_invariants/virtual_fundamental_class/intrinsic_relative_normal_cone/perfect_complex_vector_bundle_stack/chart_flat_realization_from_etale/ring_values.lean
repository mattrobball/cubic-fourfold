module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules

namespace HodgeAtoms.Stack

universe w v u

/-- Identifications of lifted rings of functions compose as the identifications of the rings. -/
theorem eqToHom_ulift_comp {X₁ X₂ X₃ : CommRingCat.{0}} (hx : X₁ = X₂) (h₂ : X₂ = X₃)
    (hΓ : CommRingCat.of (ULift.{w} X₁) = CommRingCat.of (ULift.{w} X₃)) (s : ULift.{w} X₁) (t : X₃)
    (h : (eqToHom hΓ).hom s = ULift.up t) : (eqToHom h₂).hom ((eqToHom hx).hom s.down) = t := by
  subst hx
  subst h₂
  exact congrArg ULift.down h

/-- The restriction of functions along an identification of schemes is the identification of the
rings of functions. -/
theorem bigRingCatSheaf_map_eqToHom {V : Scheme.{0}} {A B : Over V} (f : A ⟶ B)
    (h : A.left = B.left) (hf : f.left = eqToHom h) (x : Scheme.Γ.obj (op B.left)) :
    (Scheme.bigRingCatSheaf V).obj.map f.op x =
      (eqToHom (congrArg (fun T => Scheme.Γ.obj (op T)) h.symm)).hom x := by
  change (Scheme.Γ.map f.left.op).hom x = _
  rw [hf]
  have : ∀ {T T' : Scheme.{0}} (h : T = T') (x : Scheme.Γ.obj (op T')),
      (Scheme.Γ.map (eqToHom h).op).hom x =
        (eqToHom (congrArg (fun T => Scheme.Γ.obj (op T)) h.symm)).hom x := by
    intro T T' h x
    subst h
    change (Scheme.Γ.map (𝟙 (op T))).hom x = x
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact this h x

/-- The identification of the structure sheaf of the slice over a point of the big flat site with
the functions on schemes over its base, evaluated at a point whose base is a given scheme. -/
theorem flatSlice_ringIso_value
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (Y : AsSmall.{w} F.CoGrothendieck) :
    let D := flatSlice_vectorModuleRealizationBundle F site Y
    let T := site.structureSheafAsSmall.{v, u, w}
    let V := ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj Y).base.left
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let p : Over Y ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj Y)
    ∀ (B : Over Y) (A : Over V) (ε : A ⟶ p.obj B) (hA : A.left = (p.obj B).left)
      (_ : ε.left = eqToHom hA) (t : Scheme.Γ.obj (op A.left))
      (hΓ : T.obj.obj (op B.left) =
        CommRingCat.of (ULift.{max 1 v u w} (Scheme.Γ.obj (op A.left))))
      (s : T.obj.obj (op B.left)) (_ : (eqToHom hΓ).hom s = ULift.up t),
      (Scheme.bigRingCatSheaf V).obj.map ε.op
        (D.ringIso.hom.app (op B) (show (ringCatSheaf (T.over Y)).obj.obj (op B) from s)).down =
          t := by
  intro D T V Q p B A ε hA hε t hΓ s hs
  have hsite := flatSlice_ringedSchemeSite F site ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj Y)
  have hx := congrArg (fun G => G.obj (op ((Over.post (AsSmall.down :
    AsSmall.{w} F.CoGrothendieck ⥤ _)).obj B))) hsite.2.2
  rw [D.ringIso_hom_app]
  refine (bigRingCatSheaf_map_eqToHom ε hA hε _).trans ?_
  exact eqToHom_ulift_comp hx (congrArg (fun T => Scheme.Γ.obj (op T)) hA.symm) hΓ s t hs

/-- The identification of the structure sheaf of the slice at a chart with the structure sheaf of
the chart carries a global function to itself. -/
theorem normalChartSliceStructureIso_inv_toSheafify {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
    (s : globalFunctions Q.V.obj) :
    (normalChartSliceStructureIso hX Z).inv.hom.app (op Q)
        ((toSheafify (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
          (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)).app (op Q) s) =
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app
          (op ((Over.forget Z).obj ((sliceChartFunctor hX Z).obj Q))) s := by
  have hS : ∀ X' : StackInGroupoids.{u}, Presheaf.IsSheaf (etaleTopology X'.toSchPseudofunctor)
      (structurePresheaf X'.toSchPseudofunctor) := fun X' =>
    (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).2
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).1 (structurePresheaf_isSheaf X'))
  have hY := hS X
  have hC := hS (ofAlgSpace Z.V)
  have h := normalChartSliceStructureIso_inv_inv_app_apply hX Z hY hC Q
    ((toSheafify (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
      (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)).app (op Q) s)
  have h1 : ∀ x, (isoSheafify (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor) hC).inv.app
      (op Q) ((isoSheafify (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor) hC).hom.app
        (op Q) x) = x := fun x =>
    ConcreteCategory.congr_hom (((isoSheafify (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
      hC).app (op Q)).hom_inv_id) x
  have h2 : ∀ (B) (y), (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).hom.app B
      ((isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app B y) = y := fun B y =>
    ConcreteCategory.congr_hom (((isoSheafify (etaleTopology X.toSchPseudofunctor)
      hY).app B).inv_hom_id) y
  let B := (sliceChartFunctor hX Z).obj Q
  exact (h2 (op ((Over.forget Z).obj B)) _).symm.trans (congrArg
    (fun y => (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).hom.app
      (op ((Over.forget Z).obj B)) y) (h.trans (h1 s)))

end HodgeAtoms.Stack
