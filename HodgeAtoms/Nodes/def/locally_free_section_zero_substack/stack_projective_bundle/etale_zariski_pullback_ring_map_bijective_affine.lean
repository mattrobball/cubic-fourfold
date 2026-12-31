module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_geometric_affine_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.ring_naturality
import Mathlib.CategoryTheory.Sites.Sheafification
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.TensorQuasicoherent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The structure-ring comparison of `etaleZariskiRingedToposMorphism` is an
isomorphism at the affine étale chart corresponding to an affine open `U`:
adjoining the section map `γ` from the definition, the presheaf pullback at
that chart is computed by the initial object `(U, id)`, and étale descent for
the structure sheaf over the affine `U` identifies the sheafified sections
with `O(G(U))`. -/
@[blueprint "etale_zariski_pullback_ring_map_bijective_affine"]
theorem etaleZariskiPullbackRingMapBijectiveAffine (P : Scheme.{u}) (U : P.Opens)
    (hU : IsAffine U.toScheme) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    Nonempty (IsIso ((Sheaf.modulePullbackRingMap
      (etaleZariskiRingedToposMorphism P)).hom.app (op (G.obj U)))) := by
  classical
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
  let e : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
  let J₀ := Opens.grothendieckTopology P
  let J := e.inverse.inducedTopology J₀
  let K := etaleTopology Y
  let F := e.inverse ⋙ G
  letI : G.IsContinuous J₀ K :=
    openRestriction_isContinuous Y P G
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  letI : F.IsContinuous J K := Functor.isContinuous_comp e.inverse G J J₀ K
  letI : RepresentablyFlat F := etaleZariskiOpenInclusion_flat P
  let g : GeometricMorphism J K :=
    { L := F.sheafPullback (Type (u + 1)) J K
      R := F.sheafPushforwardContinuous _ J K
      adj := F.sheafAdjunctionContinuous _ J K
      preservesFiniteLimits :=
        Functor.sheafPullbackConstruction.preservesFiniteLimits F _ J K }
  let φ := etaleZariskiRingedToposMorphism P
  let A := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
  let B := structureSheafCommRing Y
  have hgφ : φ.geometric = g := rfl
  show Nonempty (IsIso ((Sheaf.modulePullbackRingMap φ).hom.app (Opposite.op (G.obj U))))
  letI : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let C := P.restrictFunctor ⋙ Over.forget P
  let γ : ∀ W : P.Opens, P.ringCatSheaf.obj.obj (op W) →+*
      globalFunctions (yoneda.obj (C.obj W)) := fun W =>
    (representedGlobalSectionsEvaluation (C.obj W)).symm.toRingHom.comp
      (P.restrictFunctorΓ.inv.app (op W)).hom
  let η := toSheafify K (structurePresheaf Y)
  let hdef : A ⟶ (F.sheafPushforwardContinuous CommRingCat J K).obj B :=
    ⟨({ app := fun V => CommRingCat.ofHom
          ((γ (e.inverse.obj V.unop)).comp ULift.ringEquiv.toRingHom)
        naturality := by
          intro V₁ V₂ i
          ext a
          change γ (e.inverse.obj V₂.unop)
              ((P.ringCatSheaf.obj.map (e.inverse.op.map i)) a.down) =
            (structurePresheaf Y).map (G.map (e.inverse.map i.unop)).op
              (γ (e.inverse.obj V₁.unop) a.down)
          let δ₀ := toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)
          have hd := ConcreteCategory.congr_hom
            (δ₀.naturality (G.map (e.inverse.map i.unop)).op)
            (γ (e.inverse.obj V₁.unop) a.down)
          have hl := openRestriction_ringNaturality Y P G (fun _ => rfl)
            (fun _ => HEq.rfl) γ (fun _ _ _ _ => rfl) (e.inverse.map i.unop) a.down
          let d := (isoSheafify K (structurePresheaf_isSheaf (schemeStack P))).app (op (G.obj (e.inverse.obj V₂.unop)))
          have hinv : Function.LeftInverse (fun x => d.inv x) (fun x => d.hom x) :=
            fun x => ConcreteCategory.congr_hom d.hom_inv_id x
          exact (hinv.injective (hd.trans hl)).symm } :
        A.obj ⟶ F.op ⋙ structurePresheaf Y) ≫ Functor.whiskerLeft F.op η⟩
  let δ := Classical.choose (ringedDirectImage_precomposition F g rfl)
  have hstruct : φ.structureMap =
      ((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B).symm
        (hdef ≫ δ.hom.app B) := rfl
  let kdef : A ⟶ (ringedDirectImage g).obj B := hdef ≫ δ.hom.app B
  have hkdef : (RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B
      φ.structureMap = kdef := by
    rw [hstruct]
    exact Equiv.apply_symm_apply _ _
  -- The unit module is quasi-coherent, via its one-generator presentation.
  let M0 : SheafOfModules.{u + 1} (ringCatSheaf A) :=
    SheafOfModules.unit (ringCatSheaf A)
  have hM0 : SheafOfModules.isQuasicoherent (ringCatSheaf A) M0 := by
    apply SheafOfModules.Presentation.isQuasicoherent
    exact SheafOfModules.presentationOfIsCokernelFree
      (0 : SheafOfModules.free PUnit.{u + 2} ⟶ SheafOfModules.free PUnit.{u + 2})
      (TauCeti.SheafOfModules.freePUnitIsoUnit (ringCatSheaf A)).hom (by simp)
      (Stacks.CategoryTheory.Limits.isColimitCokernelCoforkOfIso
        (TauCeti.SheafOfModules.freePUnitIsoUnit (ringCatSheaf A)))
  have hUnitMod := etaleZariskiQcUnitGeometricAffineSections P U hU M0 hM0
  let X : Sheaf J (Type (u + 1)) :=
    (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M0
  have h1 : ∀ x : M0.val.obj (op (e.functor.obj U)),
      (((Sheaf.moduleInverseImageDirectImageAdjunction φ).unit.app M0).val.app
        (op (e.functor.obj U))) x =
      (φ.geometric.adj.unit.app X).hom.app (op (e.functor.obj U)) x := fun x => rfl
  have hUnitX : Function.Bijective
      ((φ.geometric.adj.unit.app X).hom.app (op (e.functor.obj U))) := by
    have hfun : (⇑((φ.geometric.adj.unit.app X).hom.app (op (e.functor.obj U)))) =
        ⇑(((Sheaf.moduleInverseImageDirectImageAdjunction φ).unit.app M0).val.app
          (op (e.functor.obj U))) :=
      funext fun x => (h1 x).symm
    rw [hfun]
    exact hUnitMod
  let UJ := (sheafCommRingEquivCommRingObj J).functor ⋙
    CommRingObjCat.forget (Sheaf J (Type (u + 1)))
  let UK := (sheafCommRingEquivCommRingObj K).functor ⋙
    CommRingObjCat.forget (Sheaf K (Type (u + 1)))
  have hXU : ∀ x : X.obj.obj (op (e.functor.obj U)),
      (φ.geometric.adj.unit.app X).hom.app (op (e.functor.obj U)) x =
        (φ.geometric.adj.unit.app (UJ.obj A)).hom.app (op (e.functor.obj U)) x :=
    fun x => rfl
  have hUnitUJ : Function.Bijective
      ((φ.geometric.adj.unit.app (UJ.obj A)).hom.app (op (e.functor.obj U))) := by
    have hfun : (⇑((φ.geometric.adj.unit.app (UJ.obj A)).hom.app
          (op (e.functor.obj U)))) =
        ⇑((φ.geometric.adj.unit.app X).hom.app (op (e.functor.obj U))) :=
      funext fun x => (hXU x).symm
    rw [hfun]
    exact hUnitX
  -- Agreement of the ringed and geometric adjunctions, evaluated at `U`.
  have hagr := (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement
    g A B).1 φ.structureMap
  rw [hkdef] at hagr
  have hid : (RingedToposMorphism.underlyingDirectImageIdentification g).inv.app B =
      𝟙 _ := rfl
  have heinv : ∀ y : (g.L.obj (UJ.obj A)).obj.obj (op (G.obj U)),
      ((RingedToposMorphism.underlyingInverseImageIdentification g).hom.app A).hom.app
        (op (G.obj U)) y = y := fun y => rfl
  have hRmap : ∀ (ψ : g.L.obj (UJ.obj A) ⟶ UK.obj B)
      (y : (g.R.obj (g.L.obj (UJ.obj A))).obj.obj (op (e.functor.obj U))),
      (g.R.map ψ).hom.app (op (e.functor.obj U)) y =
        ψ.hom.app (op (G.obj U)) y := fun ψ y => rfl
  have hUK : ∀ y : ((ringedInverseImage g).obj A).obj.obj (op (G.obj U)),
      (UK.map φ.structureMap).hom.app (op (G.obj U)) y =
        (φ.structureMap.hom.app (op (G.obj U))) y := fun y => rfl
  have hring : ∀ y : ((ringedInverseImage φ.geometric).obj A).obj.obj (op (G.obj U)),
      ((Sheaf.modulePullbackRingMap φ).hom.app (op (G.obj U))) y =
        (φ.structureMap.hom.app (op (G.obj U))) y := fun y => rfl
  have key : ∀ x : A.obj.obj (op (e.functor.obj U)),
      ((Sheaf.modulePullbackRingMap φ).hom.app (op (G.obj U)))
          ((φ.geometric.adj.unit.app (UJ.obj A)).hom.app (op (e.functor.obj U)) x) =
        (δ.hom.app B).hom.app (op (e.functor.obj U))
          (hdef.hom.app (op (e.functor.obj U)) x) := by
    intro x
    have happ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hagr) (op (e.functor.obj U))) x
    rw [Adjunction.homEquiv_unit] at happ
    simp only [Functor.map_comp] at happ
    rw [hid] at happ
    simp only [CategoryTheory.CategoryStruct.id] at happ
    with_unfolding_all
      refine happ.symm.trans ?_
    rfl
  -- Bijectivity of the factors of `hdef ≫ δ.hom.app B` at `U`.
  have hδbij : Function.Bijective ((δ.hom.app B).hom.app (op (e.functor.obj U))) := by
    have hiso : IsIso ((δ.hom.app B).hom.app (op (e.functor.obj U))) := inferInstance
    exact (ConcreteCategory.isIso_iff_bijective _).mp hiso
  have hsComm : Presheaf.IsSheaf K (structurePresheaf Y) := by
    have h1 := (Presheaf.isSheaf_iff_isSheaf_forget K
      (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat) (forget RingCat)).1
      (structurePresheaf_isSheaf (schemeStack P))
    exact (Presheaf.isSheaf_iff_isSheaf_forget K (structurePresheaf Y)
      (forget CommRingCat)).2 h1
  have hηbij : Function.Bijective (η.app (op (G.obj U))) := by
    have hisoη : IsIso η := isIso_toSheafify K hsComm
    letI := hisoη
    have hiso : IsIso (η.app (op (G.obj U))) := inferInstance
    exact (ConcreteCategory.isIso_iff_bijective _).mp hiso
  have hγbij : Function.Bijective (γ U) := by
    have hinvbij : Function.Bijective ((P.restrictFunctorΓ.inv.app (op U)).hom) := by
      have hiso : IsIso (P.restrictFunctorΓ.inv.app (op U)) := inferInstance
      exact (ConcreteCategory.isIso_iff_bijective _).mp hiso
    have hfun : (⇑(γ U)) =
        ⇑(representedGlobalSectionsEvaluation (C.obj U)).symm ∘
          ⇑((P.restrictFunctorΓ.inv.app (op U)).hom) := rfl
    rw [hfun]
    exact ((representedGlobalSectionsEvaluation (C.obj U)).symm.toEquiv.bijective).comp
      hinvbij
  have hhfun : ∀ x : A.obj.obj (op (e.functor.obj U)),
      hdef.hom.app (op (e.functor.obj U)) x =
        η.app (op (G.obj U)) ((γ U) (ULift.ringEquiv x)) := fun x => rfl
  have hdefbij : Function.Bijective (hdef.hom.app (op (e.functor.obj U))) := by
    have hfun : (⇑(hdef.hom.app (op (e.functor.obj U)))) =
        ⇑(η.app (op (G.obj U))) ∘ ⇑(γ U) ∘ ⇑ULift.ringEquiv.toRingHom :=
      funext fun x => hhfun x
    rw [hfun]
    exact (hηbij.comp hγbij).comp (EquivLike.bijective ULift.ringEquiv)
  -- Cancel the geometric unit.
  have hcompbij : Function.Bijective
      (⇑((Sheaf.modulePullbackRingMap φ).hom.app (op (G.obj U))) ∘
        ⇑((φ.geometric.adj.unit.app (UJ.obj A)).hom.app (op (e.functor.obj U)))) := by
    have hfun : (⇑((Sheaf.modulePullbackRingMap φ).hom.app (op (G.obj U))) ∘
          ⇑((φ.geometric.adj.unit.app (UJ.obj A)).hom.app (op (e.functor.obj U)))) =
        ⇑((δ.hom.app B).hom.app (op (e.functor.obj U))) ∘
          ⇑(hdef.hom.app (op (e.functor.obj U))) :=
      funext fun x => key x
    rw [hfun]
    exact hδbij.comp hdefbij
  have hringbij : Function.Bijective
      ((Sheaf.modulePullbackRingMap φ).hom.app (op (G.obj U))) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · obtain ⟨x, rfl⟩ := hUnitUJ.surjective a
      obtain ⟨y, rfl⟩ := hUnitUJ.surjective b
      have hxy := hcompbij.injective hab
      rw [hxy]
    · obtain ⟨x, hx⟩ := hcompbij.surjective z
      exact ⟨_, hx⟩
  exact ⟨(ConcreteCategory.isIso_iff_bijective _).mpr hringbij⟩

end HodgeAtoms.SchemeEtaleZariski
