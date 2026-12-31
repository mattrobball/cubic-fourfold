module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_succ
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.pullbackTrivialObjIso_eq_unitIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_unit_rank
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Affine `n`-space `Spec R[X₀, …, Xₙ₋₁]` regarded as a stack over `Spec R`. -/
def affineSpaceStack (R : Type u) [CommRing R] (n : ℕ) :
    StackOver (Spec (CommRingCat.of R)) :=
  ⟨schemeStack (Spec (CommRingCat.of (MvPolynomial (Fin n) R))),
    schemeStackMap (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)))⟩

/-- The carrier of the trivial rank-one module `stackFiniteLocallyFree_unit Z` is isomorphic
to the unit module sheaf `𝒪_Z` on the big fppf site of `Z`. -/
theorem stackFiniteLocallyFree_unit_carrierIso (Z : StackInGroupoids.{u}) :
    Nonempty ((stackFiniteLocallyFree_unit Z).carrier ≅
      _root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))) := by
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
  have htriv_hom : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T),
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))).symm ≫
        (finiteLocallyFree_trivialPullbackIso f).hom.hom =
      (InvertibleSheaf.pullbackTrivialObjIso f).hom := by
    intro T' T f
    have hinv := finiteLocallyFree_trivialPullbackIso_inv_hom f
    have hcomp : (finiteLocallyFree_trivialPullbackIso f).inv.hom ≫
        (finiteLocallyFree_trivialPullbackIso f).hom.hom = 𝟙 _ :=
      congrArg (fun k => k.hom) (finiteLocallyFree_trivialPullbackIso f).inv_hom_id
    rw [hinv, Category.assoc] at hcomp
    have hmul := congrArg ((InvertibleSheaf.pullbackTrivialObjIso f).hom ≫ ·) hcomp
    simpa [Category.assoc] using hmul
  have hnat : ∀ {y y' : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ} (f : y ⟶ y')
      (s : Γ((InvertibleSheaf.trivial y.unop.base).obj, ⊤)),
      ((InvertibleSheaf.trivialObjIsoUnit y'.unop.base).hom.val.app (op ⊤)).hom
          (stackFiniteLocallyFree_restrictOfTrans
            (fun z => (InvertibleSheaf.toFiniteLocallyFree z.base).obj (InvertibleSheaf.trivial z.base))
            (fun g => finiteLocallyFree_trivialPullbackIso g.base) f.unop s) =
        f.unop.base.appTop.hom
          (((InvertibleSheaf.trivialObjIsoUnit y.unop.base).hom.val.app (op ⊤)).hom s) := by
    intro y y' f s
    let g := f.unop.base
    let uY := InvertibleSheaf.trivialObjIsoUnit y.unop.base
    let uY' := InvertibleSheaf.trivialObjIsoUnit y'.unop.base
    have h1 : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g
          ((InvertibleSheaf.toFiniteLocallyFree y.unop.base).obj
            (InvertibleSheaf.trivial y.unop.base))).symm ≫
        (finiteLocallyFree_trivialPullbackIso g).hom.hom) ≫ uY'.hom =
        (Scheme.Modules.pullback g).map uY.hom ≫ (Scheme.Modules.pullbackObjUnitIso g).hom := by
      rw [htriv_hom g, pullbackTrivialObjIso_eq_unitIso g]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, uY, uY']
    have h2 := congrArg (fun φ => φ.app ⊤ (g.pullbackSections
      (InvertibleSheaf.trivial y.unop.base).obj ⊤ s)) h1
    have hnat_pb := g.pullbackSections_naturality
      (InvertibleSheaf.trivial y.unop.base).obj ⊤ uY.hom s
    have hε : ∀ r : Γ(y.unop.base, ⊤),
        (Scheme.Modules.pullbackObjUnitIso g).hom.app ⊤
          (g.pullbackSections (𝟙_ y.unop.base.Modules) ⊤ r) = g.appTop.hom r := fun r => by
      have h := g.pullbackObjUnitIso_hom_app_pullbackSections_ε ⊤ r
      rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε] at h
      exact h
    exact h2.trans ((congrArg
      (fun t => (Scheme.Modules.pullbackObjUnitIso g).hom.app ⊤ t) hnat_pb).trans
      (hε (uY.hom.app ⊤ s)))
  let hom : (stackFiniteLocallyFree_unit Z).carrier ⟶ _root_.SheafOfModules.unit R :=
    ⟨{ app := fun y => (InvertibleSheaf.trivialObjIsoUnit y.unop.base).hom.val.app (op ⊤)
       naturality := fun {y y'} f => by
         apply ModuleCat.hom_ext
         apply LinearMap.ext
         intro s
         exact hnat f s }⟩
  let inv : _root_.SheafOfModules.unit R ⟶ (stackFiniteLocallyFree_unit Z).carrier :=
    ⟨{ app := fun y => (InvertibleSheaf.trivialObjIsoUnit y.unop.base).inv.val.app (op ⊤)
       naturality := fun {y y'} f => by
         apply ModuleCat.hom_ext
         apply LinearMap.ext
         intro r
         let uY := InvertibleSheaf.trivialObjIsoUnit y.unop.base
         let uY' := InvertibleSheaf.trivialObjIsoUnit y'.unop.base
         let r0 : Γ(y.unop.base, ⊤) := r
         have hinj : Function.Injective (uY'.hom.val.app (op ⊤)).hom := by
           intro a b hab
           have h := congrArg (uY'.inv.val.app (op ⊤)).hom hab
           have hcancel : ∀ x, (uY'.inv.val.app (op ⊤)).hom ((uY'.hom.val.app (op ⊤)).hom x) = x :=
             fun x => congrArg (fun φ => (φ.val.app (op ⊤)).hom x) uY'.hom_inv_id
           simpa [hcancel] using h
         apply hinj
         have hcancel_y : (uY.hom.val.app (op ⊤)).hom ((uY.inv.val.app (op ⊤)).hom r0) = r0 :=
           congrArg (fun φ => (φ.val.app (op ⊤)).hom r0) uY.inv_hom_id
         have hcancel_y' :
             (uY'.hom.val.app (op ⊤)).hom
               ((uY'.inv.val.app (op ⊤)).hom (f.unop.base.appTop.hom r0)) =
               f.unop.base.appTop.hom r0 :=
           congrArg (fun φ => (φ.val.app (op ⊤)).hom (f.unop.base.appTop.hom r0)) uY'.inv_hom_id
         have hnat_app := hnat f ((uY.inv.val.app (op ⊤)).hom r0)
         exact hcancel_y'.trans ((congrArg f.unop.base.appTop.hom hcancel_y.symm).trans hnat_app.symm) }⟩
  refine ⟨{ hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact congrArg (fun φ => (φ.val.app (op ⊤)).hom s)
      (InvertibleSheaf.trivialObjIsoUnit y.unop.base).hom_inv_id
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact congrArg (fun φ => (φ.val.app (op ⊤)).hom r)
      (InvertibleSheaf.trivialObjIsoUnit y.unop.base).inv_hom_id

/-- The carrier of `stackFiniteLocallyFree_zero Z` is isomorphic to the empty product of copies
of the unit module sheaf `𝒪_Z`. -/
theorem stackFiniteLocallyFree_zero_carrierIso_limit (Z : StackInGroupoids.{u}) :
    Nonempty ((stackFiniteLocallyFree_zero Z).carrier ≅
      Limits.limit (Discrete.functor fun _ : ULift.{u} (Fin 0) =>
        _root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)))) := by
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
  let D := Discrete.functor fun _ : ULift.{u} (Fin 0) => _root_.SheafOfModules.unit R
  have hzero : 𝟙 (stackFiniteLocallyFree_zero Z).carrier = 0 := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    have hZ : IsZero (((stackFiniteLocallyFree_zero Z).pullback y.unop).obj) :=
      stackFiniteLocallyFree_zero_pullback_obj_isZero y.unop
    let e1 : ((stackFiniteLocallyFree_zero Z).carrier.val.obj y) ≅
        ((Scheme.Modules.pullback (𝟙 y.unop.base)).obj
          ((stackFiniteLocallyFree_zero Z).pullback y.unop).obj).val.obj (op ⊤) :=
      { hom := ((stackFiniteLocallyFree_zero Z).pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop)))
        inv := ((stackFiniteLocallyFree_zero Z).pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))
        hom_inv_id := congrArg (fun q => q.app (op (Over.mk (𝟙 y.unop))))
          ((stackFiniteLocallyFree_zero Z).pullbackIso y.unop).hom_inv_id
        inv_hom_id := congrArg (fun q => q.app (op (Over.mk (𝟙 y.unop))))
          ((stackFiniteLocallyFree_zero Z).pullbackIso y.unop).inv_hom_id }
    let e2 : ((Scheme.Modules.pullback (𝟙 y.unop.base)).obj
          ((stackFiniteLocallyFree_zero Z).pullback y.unop).obj).val.obj (op ⊤) ≅
        ((stackFiniteLocallyFree_zero Z).pullback y.unop).obj.val.obj (op ⊤) :=
      (Scheme.Modules.sectionsFunctor (X := y.unop.base) ⊤).mapIso
        ((Scheme.Modules.pullbackId y.unop.base).app
          ((stackFiniteLocallyFree_zero Z).pullback y.unop).obj)
    have h0top : IsZero (((stackFiniteLocallyFree_zero Z).pullback y.unop).obj.val.obj (op ⊤)) :=
      (Scheme.Modules.sectionsFunctor (X := y.unop.base) ⊤).map_isZero hZ
    have h0obj : IsZero ((stackFiniteLocallyFree_zero Z).carrier.val.obj y) :=
      h0top.of_iso (e1 ≪≫ e2)
    have hsub : Subsingleton ((stackFiniteLocallyFree_zero Z).carrier.val.obj y) := by
      refine ⟨fun a b => ?_⟩
      let idM : ((stackFiniteLocallyFree_zero Z).carrier.val.obj y) ⟶
          ((stackFiniteLocallyFree_zero Z).carrier.val.obj y) := 𝟙 _
      let zeroM : ((stackFiniteLocallyFree_zero Z).carrier.val.obj y) ⟶
          ((stackFiniteLocallyFree_zero Z).carrier.val.obj y) := 0
      have h1 : idM.hom a = zeroM.hom a :=
        congrArg (fun φ => φ.hom a) (h0obj.eq_of_src idM zeroM)
      have h2 : idM.hom b = zeroM.hom b :=
        congrArg (fun φ => φ.hom b) (h0obj.eq_of_src idM zeroM)
      exact h1.trans h2.symm
    exact Subsingleton.elim _ _
  let c : Cone D :=
    { pt := (stackFiniteLocallyFree_zero Z).carrier
      π :=
        { app := fun j => Fin.elim0 j.as.down
          naturality := fun {j₁} => Fin.elim0 j₁.as.down } }
  have hc : IsLimit c :=
    { lift := fun _ => 0
      fac := fun _ j => Fin.elim0 j.as.down
      uniq := fun _ m _ => by
        calc m = m ≫ 𝟙 _ := (Category.comp_id m).symm
          _ = m ≫ 0 := by rw [hzero]
          _ = 0 := Limits.comp_zero }
  exact ⟨IsLimit.conePointUniqueUpToIso hc (limit.isLimit D)⟩

/-- On any stack in groupoids `Z`, for every `n : ℕ` there exists a `StackFiniteLocallyFreeModule`
of constant rank `n` whose carrier is isomorphic to the product of `n` copies of the unit sheaf
of modules `𝒪_Z`. -/
theorem exists_trivialRankModule_limit (Z : StackInGroupoids.{u}) :
    ∀ n : ℕ,
      ∃ E : StackFiniteLocallyFreeModule Z,
        (∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (E.pullback x).rank t = n) ∧
        Nonempty (E.carrier ≅
          Limits.limit (Discrete.functor fun _ : ULift.{u} (Fin n) =>
            _root_.SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))))
  | 0 => by
    refine ⟨stackFiniteLocallyFree_zero Z, ?_, stackFiniteLocallyFree_zero_carrierIso_limit Z⟩
    intro x t
    have hZ : IsZero (((stackFiniteLocallyFree_zero Z).pullback x).obj) :=
      stackFiniteLocallyFree_zero_pullback_obj_isZero x
    have hFree0 : IsZero ((FiniteLocallyFreeSheaf.free x.base PEmpty.{u + 1}).obj) := by
      have hsec : ∀ U : x.base.Opens,
          Subsingleton ((FiniteLocallyFreeSheaf.free x.base PEmpty.{u + 1}).obj.val.obj (op U)) := by
        intro U
        have e := FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := x.base) PEmpty.{u + 1} U
        exact e.toEquiv.subsingleton
      rw [Limits.IsZero.iff_id_eq_zero]
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      have := hsec U.unop
      exact Subsingleton.elim _ _
    have heq := FiniteLocallyFreeSheaf.rank_eq_of_iso (hZ.iso hFree0)
    have happly := congrArg (fun f => f t) heq
    exact happly.trans (by simp [FiniteLocallyFreeSheaf.rank_free_apply])
  | n + 1 => by
    let R := TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
    obtain ⟨M, hMrank, ⟨eN⟩⟩ := exists_trivialRankModule_limit Z n
    obtain ⟨e1⟩ := stackFiniteLocallyFree_unit_carrierIso Z
    let U := stackFiniteLocallyFree_unit Z
    let DN := Discrete.functor fun _ : ULift.{u} (Fin n) => _root_.SheafOfModules.unit R
    let D := Discrete.functor fun _ : ULift.{u} (Fin (n + 1)) => _root_.SheafOfModules.unit R
    let proj : ∀ j : Fin (n + 1),
        (stackFiniteLocallyFree_biprod M U).carrier ⟶ _root_.SheafOfModules.unit R :=
      Fin.lastCases
        (stackFiniteLocallyFree_biprod_snd M U ≫ e1.hom)
        (fun k => stackFiniteLocallyFree_biprod_fst M U ≫ eN.hom ≫ limit.π DN ⟨⟨k⟩⟩)
    let c : Cone D :=
      { pt := (stackFiniteLocallyFree_biprod M U).carrier
        π :=
          { app := fun j => proj j.as.down
            naturality := fun {j₁ j₂} φ => by
              rcases j₁ with ⟨j₁⟩
              rcases j₂ with ⟨j₂⟩
              have h : j₁ = j₂ := Discrete.eq_of_hom φ
              subst h
              simp } }
    let liftA (s : Cone D) : s.pt ⟶ M.carrier :=
      limit.lift DN
        { pt := s.pt
          π :=
            { app := fun j => s.π.app ⟨⟨j.as.down.castSucc⟩⟩
              naturality := fun {j₁ j₂} φ => by
                rcases j₁ with ⟨j₁⟩
                rcases j₂ with ⟨j₂⟩
                have h : j₁ = j₂ := Discrete.eq_of_hom φ
                subst h
                simp } } ≫ eN.inv
    let liftB (s : Cone D) : s.pt ⟶ U.carrier := s.π.app ⟨⟨Fin.last n⟩⟩ ≫ e1.inv
    have hc : IsLimit c :=
      { lift := fun s => (stackFiniteLocallyFree_biprod_exists_lift M U (liftA s) (liftB s)).choose
        fac := fun s j => by
          rcases j with ⟨⟨j⟩⟩
          have hspec :=
            (stackFiniteLocallyFree_biprod_exists_lift M U (liftA s) (liftB s)).choose_spec
          induction j using Fin.lastCases with
          | last =>
            have hpi : c.π.app ⟨⟨Fin.last n⟩⟩ = stackFiniteLocallyFree_biprod_snd M U ≫ e1.hom := by
              simp [c, proj]
            rw [hpi, ← Category.assoc, hspec.2]
            simp [liftB]
          | cast k =>
            have hpi : c.π.app ⟨⟨k.castSucc⟩⟩ =
                stackFiniteLocallyFree_biprod_fst M U ≫ eN.hom ≫ limit.π DN ⟨⟨k⟩⟩ := by
              simp [c, proj]
            rw [hpi, ← Category.assoc, hspec.1]
            simp [liftA]
        uniq := fun s m hm => by
          have hspec :=
            (stackFiniteLocallyFree_biprod_exists_lift M U (liftA s) (liftB s)).choose_spec
          apply stackFiniteLocallyFree_biprod_hom_ext M U
          · rw [hspec.1]
            apply (cancel_mono eN.hom).mp
            simp only [liftA, Category.assoc, Iso.inv_hom_id, Category.comp_id]
            apply limit.hom_ext
            rintro ⟨⟨k⟩⟩
            have hpi : c.π.app ⟨⟨k.castSucc⟩⟩ =
                stackFiniteLocallyFree_biprod_fst M U ≫ eN.hom ≫ limit.π DN ⟨⟨k⟩⟩ := by
              simp [c, proj]
            have hmk := hm ⟨⟨k.castSucc⟩⟩
            rw [hpi] at hmk
            rw [limit.lift_π]
            simpa [Category.assoc] using hmk
          · rw [hspec.2]
            apply (cancel_mono e1.hom).mp
            have hpi : c.π.app ⟨⟨Fin.last n⟩⟩ = stackFiniteLocallyFree_biprod_snd M U ≫ e1.hom := by
              simp [c, proj]
            have hml := hm ⟨⟨Fin.last n⟩⟩
            rw [hpi] at hml
            simpa [liftB, Category.assoc] using hml }
    exact ⟨stackFiniteLocallyFree_biprod M U,
      stackFiniteLocallyFree_biprod_unit_rank M hMrank,
      ⟨IsLimit.conePointUniqueUpToIso hc (limit.isLimit D)⟩⟩

/-- For any commutative ring `R`, any `n : ℕ`, any stack `Y` over `Spec R`, and any
`StackFiniteLocallyFreeModule` `E` on `Y` whose underlying section presheaf is isomorphic
to `tuplePresheaf Y.X n`, the product `𝔸ⁿ_R ×_{Spec R} Y` is fibrewise equivalent over `Y`
to the total space `cartesianBundleSectionStack Y.X (bundleSectionSheaf Y.X E)` of `E`. -/
theorem exists_affineProduct_equiv_bundleSectionStack
    (R : Type u) [CommRing R] (n : ℕ)
    (Y : StackOver (Spec (CommRingCat.of R)))
    (E : StackFiniteLocallyFreeModule Y.X)
    (eSec : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      tuplePresheaf Y.X n) :
    let P := StackOver.twoFibreProduct (toBaseHomL (affineSpaceStack R n)) (toBaseHomL Y)
    let M := bundleSectionSheaf Y.X E
    let V : StackOver (Spec (CommRingCat.of R)) :=
      ⟨(cartesianBundleSectionStack Y.X M).1,
        (cartesianBundleSectionStack Y.X M).2.1.vcomp Y.toBase⟩
    ∃ e : StackOver.Hom P V,
      e.left.IsFiberwiseEquiv ∧
      e.left.vcomp (cartesianBundleSectionStack Y.X M).2.1 =
        (StackOver.twoFibreProductSnd (toBaseHomL (affineSpaceStack R n)) (toBaseHomL Y)).left := by
  intro P M V
  let A : Scheme.{u} := Spec (CommRingCat.of (MvPolynomial (Fin n) R))
  let toSpecA : A ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))
  let snd : StackOver.Hom P Y :=
    StackOver.twoFibreProductSnd (toBaseHomL (affineSpaceStack R n)) (toBaseHomL Y)
  let F_M : (Y.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ Type u :=
    M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let Tup : (Y.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ Type u :=
    (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid).obj ⋙
      CategoryTheory.forget CommRingCat ⋙
      Stacks.CategoryTheory.FunctorToTypes.pow (𝟭 (Type u)) n
  let eM : F_M ≅ Tup :=
    eqToIso (congrArg (· ⋙ CategoryTheory.forget AddCommGrpCat)
      (bundleSectionSheaf_obj Y.X E)) ≪≫
    eSec ≪≫
    eqToIso (tuplePresheaf_eq_pow Y.X n)
  -- Scheme-level bijection between `T ⟶ 𝔸ⁿ_R` over `s : T ⟶ Spec R` and `Fin n → Γ(T, ⊤)`.
  have hom_Spec_ext : ∀ {T : Scheme.{u}} {B : CommRingCat.{u}} {f g : T ⟶ Spec B},
      (Scheme.ΓSpecIso B).inv ≫ f.appTop = (Scheme.ΓSpecIso B).inv ≫ g.appTop → f = g := by
    intro T B f g h
    have hsymm : ∀ u : T ⟶ Spec B,
        (show B ⟶ Γ(T, ⊤) from ((ΓSpec.adjunction.homEquiv T (op B)).symm u).unop) =
          (Scheme.ΓSpecIso B).inv ≫ u.appTop := by
      intro u
      let ψ : B ⟶ Γ(T, ⊤) := ((ΓSpec.adjunction.homEquiv T (op B)).symm u).unop
      have hu : u = ΓSpec.adjunction.homEquiv T (op B) ψ.op :=
        ((ΓSpec.adjunction.homEquiv T (op B)).apply_symm_apply u).symm
      calc ψ = (Scheme.ΓSpecIso B).inv ≫
            ((ΓSpec.adjunction.homEquiv T (op B)) ψ.op).appTop :=
          (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv ψ).symm
        _ = (Scheme.ΓSpecIso B).inv ≫ u.appTop := by rw [← hu]
    apply (ΓSpec.adjunction.homEquiv T (op B)).symm.injective
    apply Quiver.Hom.unop_inj
    exact (hsymm f).trans (h.trans (hsymm g).symm)
  let toTuple {T : Scheme.{u}} (x : T ⟶ A) : Fin n → Γ(T, ⊤) :=
    fun i => ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R))).inv ≫
      x.appTop).hom (MvPolynomial.X i)
  let ofTuple {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R)) (v : Fin n → Γ(T, ⊤)) :
      T ⟶ A :=
    ΓSpec.adjunction.homEquiv T (op (CommRingCat.of (MvPolynomial (Fin n) R)))
      (CommRingCat.ofHom (MvPolynomial.eval₂Hom
        (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ s.appTop).hom) v)).op
  have toTuple_comp : ∀ {T' T : Scheme.{u}} (g : T' ⟶ T) (x : T ⟶ A),
      toTuple (g ≫ x) = fun i => g.appTop.hom (toTuple x i) := by
    intro T' T g x
    funext i
    change ((Scheme.ΓSpecIso _).inv ≫ (g ≫ x).appTop).hom (MvPolynomial.X i) = _
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    rfl
  have ofTuple_comp_toSpec : ∀ {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R))
      (v : Fin n → Γ(T, ⊤)), ofTuple s v ≫ toSpecA = s := by
    intro T s v
    let evalHom : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ Γ(T, ⊤) :=
      CommRingCat.ofHom (MvPolynomial.eval₂Hom
        (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ s.appTop).hom) v)
    have hnat := (ΓSpec.adjunction.homEquiv_naturality_right evalHom.op
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)).op).symm
    have hcomp : ofTuple s v ≫ toSpecA =
        ΓSpec.adjunction.homEquiv T (op (CommRingCat.of R))
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ s.appTop).op := by
      refine hnat.trans ?_
      congr 1
      apply Quiver.Hom.unop_inj
      apply CommRingCat.hom_ext
      ext r
      exact MvPolynomial.eval₂Hom_C _ _ r
    rw [hcomp]
    apply hom_Spec_ext
    exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _
  have toTuple_ofTuple : ∀ {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R))
      (v : Fin n → Γ(T, ⊤)), toTuple (ofTuple s v) = v := by
    intro T s v
    funext i
    change ((Scheme.ΓSpecIso _).inv ≫ (ofTuple s v).appTop).hom (MvPolynomial.X i) = v i
    dsimp only [ofTuple]
    rw [ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
    exact MvPolynomial.eval₂Hom_X' _ _ i
  have hom_eq_of_toTuple_eq : ∀ {T : Scheme.{u}} {x₁ x₂ : T ⟶ A},
      x₁ ≫ toSpecA = x₂ ≫ toSpecA → toTuple x₁ = toTuple x₂ → x₁ = x₂ := by
    intro T x₁ x₂ hspec htup
    apply hom_Spec_ext
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 : ∀ x : T ⟶ A,
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R))).inv ≫ x.appTop).hom
            (MvPolynomial.C r) =
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (x ≫ toSpecA).appTop).hom r := by
        intro x
        let φ : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ Γ(T, ⊤) :=
          ((ΓSpec.adjunction.homEquiv T
            (op (CommRingCat.of (MvPolynomial (Fin n) R)))).symm x).unop
        have hx : x = ΓSpec.adjunction.homEquiv T
            (op (CommRingCat.of (MvPolynomial (Fin n) R))) φ.op :=
          ((ΓSpec.adjunction.homEquiv T _).apply_symm_apply x).symm
        have hnat := (ΓSpec.adjunction.homEquiv_naturality_right φ.op
          (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)).op).symm
        have hxA : x ≫ toSpecA = ΓSpec.adjunction.homEquiv T (op (CommRingCat.of R))
            (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ≫ φ).op := by
          rw [hx]; exact hnat
        have hL : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R))).inv ≫ x.appTop = φ := by
          rw [hx]; exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ
        have hR : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (x ≫ toSpecA).appTop =
            CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ≫ φ := by
          rw [hxA]; exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _
        rw [hL, hR]
        rfl
      rw [h1 x₁, h1 x₂, hspec]
    · intro i
      exact congrFun htup i
  -- Helper lemmas for `eM` application in `Type u`.
  have eM_hom_nat : ∀ {a b : (Y.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ} (f : a ⟶ b)
      (x : F_M.obj a),
      eM.hom.app b (F_M.map f x) = Tup.map f (eM.hom.app a x) := fun f x =>
    congrArg (fun φ => φ x) (eM.hom.naturality f)
  have eM_inv_nat : ∀ {a b : (Y.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ} (f : a ⟶ b)
      (x : Tup.obj a),
      eM.inv.app b (Tup.map f x) = F_M.map f (eM.inv.app a x) := fun f x =>
    congrArg (fun φ => φ x) (eM.inv.naturality f)
  have eM_hom_inv : ∀ (a : (Y.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ) (x : F_M.obj a),
      eM.inv.app a (eM.hom.app a x) = x := fun a x =>
    congrArg (fun φ => φ x) (eM.hom_inv_id_app a)
  have eM_inv_hom : ∀ (a : (Y.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ) (x : Tup.obj a),
      eM.hom.app a (eM.inv.app a x) = x := fun a x =>
    congrArg (fun φ => φ x) (eM.inv_hom_id_app a)
  -- Build the comparison morphism `e : P ⟶ V` via `cartesianBundleSectionStack_lift`.
  let sndL : P.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := snd.left
  let secOnP : ∀ p : P.X.toSchPseudofunctor.CoGrothendieck,
      F_M.obj (op ((map sndL).obj p)) := fun p =>
    eM.inv.app (op ((map sndL).obj p)) (toTuple p.fiber.fst.down.as)
  have hsecOnP_nat : ∀ {p' p : P.X.toSchPseudofunctor.CoGrothendieck} (f : p' ⟶ p),
      secOnP p' = F_M.map ((map sndL).map f).op (secOnP p) := by
    intro p' p f
    have hfst_eq : p'.fiber.fst.down.as = f.base ≫ p.fiber.fst.down.as :=
      Discrete.eq_of_hom f.fiber.fst
    have htup : toTuple p'.fiber.fst.down.as =
        Tup.map ((map sndL).map f).op (toTuple p.fiber.fst.down.as) := by
      have h1 : toTuple p'.fiber.fst.down.as = toTuple (f.base ≫ p.fiber.fst.down.as) :=
        congrArg toTuple hfst_eq
      exact h1.trans (toTuple_comp f.base p.fiber.fst.down.as)
    dsimp only [secOnP]
    exact (congrArg (eM.inv.app (op ((map sndL).obj p'))) htup).trans
      (eM_inv_nat ((map sndL).map f).op (toTuple p.fiber.fst.down.as))
  let eLeft : P.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor :=
    cartesianBundleSectionStack_lift M sndL secOnP hsecOnP_nat
  have heProj : eLeft.vcomp (cartesianBundleSectionStack Y.X M).2.1 = sndL :=
    cartesianBundleSectionStack_lift_proj M sndL secOnP hsecOnP_nat
  have heToBase : eLeft.vcomp V.toBase = P.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    have h1 : Y.str (((cartesianBundleSectionStack Y.X M).2.1.app (.mk (op T))).toFunctor.obj
        ((eLeft.app (.mk (op T))).toFunctor.obj x)) =
      Y.str ((sndL.app (.mk (op T))).toFunctor.obj x) :=
      congrArg (fun τ : P.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor =>
        Y.str ((τ.app (.mk (op T))).toFunctor.obj x)) heProj
    exact h1.trans (snd.str_app T x)
  let e : StackOver.Hom P V := Over.homMk eLeft heToBase
  refine ⟨e, ?_, heProj⟩
  -- Prove `eLeft.IsFiberwiseEquiv` via `isFiberwiseEquiv_of_map_isEquivalence` and the
  -- representability equivalence of `cartesianBundleSectionStack`.
  apply isFiberwiseEquiv_of_map_isEquivalence
  obtain ⟨univ, hCompEquiv, _, _, hsec⟩ := cartesianBundleSectionStack_represents_explicit Y.X M
  let projV := (cartesianBundleSectionStack Y.X M).2.1
  let compV : (V.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ F_M.Elements :=
    { obj := fun v => ⟨univ.1 v⟩
      map := fun f => ⟨(map projV).op.map f, univ.2 f⟩
      map_id := fun v => Functor.Elements.Hom.ext ((map projV).op.map_id v)
      map_comp := fun f g => Functor.Elements.Hom.ext ((map projV).op.map_comp f g) }
  have : compV.IsEquivalence := hCompEquiv
  let eElem : F_M.Elements ⥤ Tup.Elements :=
    { obj := fun a => Tup.elementsMk a.obj (eM.hom.app a.obj a.val)
      map := fun {a b} f =>
        @Functor.Elements.homMk _ _ _
          (Tup.elementsMk a.obj (eM.hom.app a.obj a.val))
          (Tup.elementsMk b.obj (eM.hom.app b.obj b.val))
          f.hom ((eM_hom_nat f.hom a.val).symm.trans (congrArg (eM.hom.app b.obj) f.map_val))
      map_id := fun _ => Functor.Elements.Hom.ext rfl
      map_comp := fun _ _ => Functor.Elements.Hom.ext rfl }
  let eElemInv : Tup.Elements ⥤ F_M.Elements :=
    { obj := fun a => F_M.elementsMk a.obj (eM.inv.app a.obj a.val)
      map := fun {a b} f =>
        @Functor.Elements.homMk _ _ _
          (F_M.elementsMk a.obj (eM.inv.app a.obj a.val))
          (F_M.elementsMk b.obj (eM.inv.app b.obj b.val))
          f.hom ((eM_inv_nat f.hom a.val).symm.trans (congrArg (eM.inv.app b.obj) f.map_val))
      map_id := fun _ => Functor.Elements.Hom.ext rfl
      map_comp := fun _ _ => Functor.Elements.Hom.ext rfl }
  have : eElem.IsEquivalence :=
    Functor.IsEquivalence.mk' eElemInv
      (NatIso.ofComponents (fun a => Functor.Elements.isoMk (Iso.refl a.obj) (by
        change F_M.map (𝟙 a.obj) a.val = eM.inv.app a.obj (eM.hom.app a.obj a.val)
        rw [F_M.map_id]
        exact (eM_hom_inv a.obj a.val).symm))
        (fun _ => Functor.Elements.Hom.ext (by simp [eElem, eElemInv])))
      (NatIso.ofComponents (fun a => Functor.Elements.isoMk (Iso.refl a.obj) (by
        change Tup.map (𝟙 a.obj) (eM.hom.app a.obj (eM.inv.app a.obj a.val)) = a.val
        rw [Tup.map_id]
        exact eM_inv_hom a.obj a.val))
        (fun _ => Functor.Elements.Hom.ext (by simp [eElem, eElemInv])))
  -- Compare `Φ = (map eLeft).op ⋙ compV ⋙ eElem` with the direct functor `Ψ` on `P`.
  let Φ : (P.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ Tup.Elements :=
    (map eLeft).op ⋙ compV ⋙ eElem
  let Ψ : (P.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ Tup.Elements :=
    { obj := fun p => Tup.elementsMk (op ((map sndL).obj p.unop))
        (toTuple p.unop.fiber.fst.down.as)
      map := fun {p₁ p₂} f =>
        @Functor.Elements.homMk _ _ _
          (Tup.elementsMk (op ((map sndL).obj p₁.unop)) (toTuple p₁.unop.fiber.fst.down.as))
          (Tup.elementsMk (op ((map sndL).obj p₂.unop)) (toTuple p₂.unop.fiber.fst.down.as))
          ((map sndL).map f.unop).op
          (by
            have hfst_eq : p₂.unop.fiber.fst.down.as = f.unop.base ≫ p₁.unop.fiber.fst.down.as :=
              Discrete.eq_of_hom f.unop.fiber.fst
            have h1 : toTuple p₂.unop.fiber.fst.down.as =
                toTuple (f.unop.base ≫ p₁.unop.fiber.fst.down.as) :=
              congrArg toTuple hfst_eq
            exact (h1.trans (toTuple_comp f.unop.base p₁.unop.fiber.fst.down.as)).symm)
      map_id := fun p => Functor.Elements.Hom.ext (by simp)
      map_comp := fun f g => Functor.Elements.Hom.ext (by simp) }
  have hmap_comp : map eLeft ⋙ map projV = map sndL :=
    (Pseudofunctor.CoGrothendieck.map_comp_eq eLeft projV).symm.trans (congrArg map heProj)
  let hobj_eq (p : P.X.toSchPseudofunctor.CoGrothendieck) :
      (map projV).obj ((map eLeft).obj p) = (map sndL).obj p :=
    congrArg (fun G => G.obj p) hmap_comp
  let Φ_iso_Ψ : Φ ≅ Ψ :=
    NatIso.ofComponents (fun p =>
      Functor.Elements.isoMk (eqToIso (congrArg op (hobj_eq p.unop))) (by
        have hsec_p := hsec eLeft p.unop
        have hlift_p := cartesianBundleSectionStack_lift_sec M sndL secOnP hsecOnP_nat p.unop
        have hval_FM : F_M.map (eqToHom (congrArg op (hobj_eq p.unop)))
            (univ.1 (op ((map eLeft).obj p.unop))) = secOnP p.unop := by
          rw [hsec_p, hlift_p]
          have hcomp_id :
              (eqToHom ((cartesianBundleSectionStack_base_eq M eLeft p.unop).trans
                  (congrArg (fun q => (map q).obj p.unop) heProj))).op ≫
                (eqToHom ((cartesianBundleSectionStack_base_eq M eLeft p.unop).trans
                  (congrArg (fun G => G.obj p.unop)
                    (Pseudofunctor.CoGrothendieck.map_comp_eq eLeft projV))).symm).op ≫
                eqToHom (congrArg op (hobj_eq p.unop)) = 𝟙 _ := by
            simp [eqToHom_op]
          calc F_M.map (eqToHom (congrArg op (hobj_eq p.unop)))
                (F_M.map (eqToHom _).op (F_M.map (eqToHom _).op (secOnP p.unop)))
              = F_M.map ((eqToHom _).op ≫ (eqToHom _).op ≫
                  eqToHom (congrArg op (hobj_eq p.unop))) (secOnP p.unop) := by
                simp only [Functor.map_comp]; rfl
            _ = F_M.map (𝟙 _) (secOnP p.unop) := by rw [hcomp_id]
            _ = secOnP p.unop := by simp
        change Tup.map (eqToHom (congrArg op (hobj_eq p.unop)))
            (eM.hom.app (op ((map projV).obj ((map eLeft).obj p.unop)))
              (univ.1 (op ((map eLeft).obj p.unop)))) =
          toTuple p.unop.fiber.fst.down.as
        rw [← eM_hom_nat, hval_FM]
        exact eM_inv_hom (op ((map sndL).obj p.unop)) (toTuple p.unop.fiber.fst.down.as)))
      (fun {p₁ p₂} f => by
        apply Functor.Elements.Hom.ext
        have hnat_op : ∀ {G₁ G₂ : P.X.toSchPseudofunctor.CoGrothendieck ⥤
              Y.X.toSchPseudofunctor.CoGrothendieck} (h : G₁ = G₂),
            (G₁.map f.unop).op ≫ eqToHom (congrArg (fun G => op (G.obj p₂.unop)) h) =
              eqToHom (congrArg (fun G => op (G.obj p₁.unop)) h) ≫ (G₂.map f.unop).op := by
          rintro G₁ _ rfl
          simp
        exact hnat_op hmap_comp)
  -- Show `Ψ` is an equivalence directly.
  have hΨ_faithful : Ψ.Faithful := ⟨fun {p₁ p₂} f₁ f₂ hf => by
    have hhom : (map sndL).map f₁.unop = (map sndL).map f₂.unop :=
      Quiver.Hom.op_inj (congrArg Functor.Elements.Hom.hom hf)
    apply Quiver.Hom.unop_inj
    have haux : ∀ (g₁ g₂ : p₂.unop ⟶ p₁.unop),
        (map sndL).map g₁ = (map sndL).map g₂ → g₁ = g₂ := by
      rintro ⟨b₁, fib₁⟩ ⟨b₂, fib₂⟩ h
      have hb : b₁ = b₂ := congrArg Hom.base h
      subst hb
      have hfib : fib₁ = fib₂ := by
        apply CategoricalPullback.hom_ext
        · exact Discrete.hom_eq
        · have hc := (Pseudofunctor.CoGrothendieck.Hom.congr h).trans (Category.comp_id _)
          exact (cancel_mono ((sndL.naturality b₁.op.toLoc).hom.toNatTrans.app p₁.unop.fiber)).mp hc
      subst hfib
      rfl
    exact haux f₁.unop f₂.unop hhom⟩
  have hspec_pt : ∀ (p : P.X.toSchPseudofunctor.CoGrothendieck),
      p.fiber.fst.down.as ≫ toSpecA = Y.str p.fiber.snd := by
    intro p
    have h := hom_eq (yoneda.obj (Spec (CommRingCat.of R))) p.fiber.iso.hom
    have hL : ((toBaseHomL (affineSpaceStack R n)).left.app ⟨op p.base⟩).toFunctor.obj p.fiber.fst =
        ((affineSpaceStack R n).toBase.app ⟨op p.base⟩).toFunctor.obj p.fiber.fst :=
      congrArg (fun τ => (τ.app ⟨op p.base⟩).toFunctor.obj p.fiber.fst)
        (toBaseHomL_left (affineSpaceStack R n))
    have hR : ((toBaseHomL Y).left.app ⟨op p.base⟩).toFunctor.obj p.fiber.snd =
        (Y.toBase.app ⟨op p.base⟩).toFunctor.obj p.fiber.snd :=
      congrArg (fun τ => (τ.app ⟨op p.base⟩).toFunctor.obj p.fiber.snd)
        (toBaseHomL_left Y)
    have h' := (congrArg (pt (yoneda.obj (Spec (CommRingCat.of R)))) hL).symm.trans
      (h.trans (congrArg (pt (yoneda.obj (Spec (CommRingCat.of R)))) hR))
    exact h'
  have hΨ_full : Ψ.Full := ⟨fun {p₁ p₂} k => by
    let u : (map sndL).obj p₂.unop ⟶ (map sndL).obj p₁.unop := k.hom.unop
    have hmap_val : toTuple p₂.unop.fiber.fst.down.as =
        fun i => u.base.appTop.hom (toTuple p₁.unop.fiber.fst.down.as i) :=
      k.map_val.symm
    have hspec1 : p₁.unop.fiber.fst.down.as ≫ toSpecA = Y.str p₁.unop.fiber.snd :=
      hspec_pt p₁.unop
    have hspec2 : p₂.unop.fiber.fst.down.as ≫ toSpecA = Y.str p₂.unop.fiber.snd :=
      hspec_pt p₂.unop
    have hstr_u : Y.str p₂.unop.fiber.snd = u.base ≫ Y.str p₁.unop.fiber.snd := by
      have h1 : Y.str p₂.unop.fiber.snd =
          Y.str ((Y.X.toSchPseudofunctor.map u.base.op.toLoc).toFunctor.obj p₁.unop.fiber.snd) :=
        hom_eq (yoneda.obj (Spec (CommRingCat.of R)))
          ((Y.toBase.app (.mk (op p₂.unop.base))).toFunctor.map u.fiber)
      have h2 : u.base ≫ Y.str p₁.unop.fiber.snd =
          Y.str ((Y.X.toSchPseudofunctor.map u.base.op.toLoc).toFunctor.obj p₁.unop.fiber.snd) :=
        hom_eq (yoneda.obj (Spec (CommRingCat.of R)))
          ((Y.toBase.naturality u.base.op.toLoc).inv.toNatTrans.app p₁.unop.fiber.snd)
      exact h1.trans h2.symm
    have hfst_eq : p₂.unop.fiber.fst.down.as = u.base ≫ p₁.unop.fiber.fst.down.as := by
      apply hom_eq_of_toTuple_eq
      · exact hspec2.trans (hstr_u.trans
          ((congrArg (u.base ≫ ·) hspec1.symm).trans (Category.assoc _ _ _).symm))
      · exact hmap_val.trans (toTuple_comp u.base p₁.unop.fiber.fst.down.as).symm
    let f : p₂.unop ⟶ p₁.unop :=
      { base := u.base
        fiber :=
          { fst := Discrete.eqToHom hfst_eq
            snd := u.fiber
            w := Discrete.hom_eq } }
    refine ⟨f.op, Functor.Elements.Hom.ext ?_⟩
    apply Quiver.Hom.unop_inj
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change u.fiber ≫ 𝟙 _ = u.fiber ≫ eqToHom rfl
    simp⟩
  have hΨ_essSurj : Ψ.EssSurj := ⟨fun el => by
    let S : Scheme.{u} := el.obj.unop.base
    let y : Y.X.toSchPseudofunctor.obj ⟨op S⟩ := el.obj.unop.fiber
    let v : Fin n → Γ(S, ⊤) := el.val
    let x : S ⟶ A := ofTuple (Y.str y) v
    have hxspec : x ≫ toSpecA = Y.str y := ofTuple_comp_toSpec (Y.str y) v
    have hiso_obj : ((toBaseHomL (affineSpaceStack R n)).left.app ⟨op S⟩).toFunctor.obj ⟨⟨x⟩⟩ =
        ((toBaseHomL Y).left.app ⟨op S⟩).toFunctor.obj y := by
      rw [toBaseHomL_left (affineSpaceStack R n), toBaseHomL_left Y]
      exact ULift.ext (Discrete.ext hxspec)
    let p : P.X.toSchPseudofunctor.CoGrothendieck :=
      ⟨S, { fst := ⟨⟨x⟩⟩
            snd := y
            iso := eqToIso hiso_obj }⟩
    refine ⟨op p, ⟨Functor.Elements.isoMk (Iso.refl el.obj) (by
      change Tup.map (𝟙 el.obj) (toTuple x) = v
      rw [Tup.map_id]
      exact toTuple_ofTuple (Y.str y) v)⟩⟩⟩
  have : Ψ.IsEquivalence := {}
  have : Φ.IsEquivalence := Functor.isEquivalence_of_iso Φ_iso_Ψ.symm
  have : (map eLeft).op.IsEquivalence :=
    Functor.isEquivalence_of_comp_right (map eLeft).op (compV ⋙ eElem)
  exact (map eLeft).op.asEquivalence.unop.isEquivalence_functor

/-- For any commutative ring `R`, any `n : ℕ`, and any Deligne-Mumford stack `Y` over `Spec R`,
there exist a rank-`n` trivial finite locally free module `E` on `Y`, a vector bundle total-space
package `bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY n E` (as used by
`rationalChowVectorBundleHomotopy`), and a fibrewise equivalence over `Y` from
`𝔸ⁿ_R ×_{Spec R} Y` to the total space of `bundle`. -/
theorem exists_affineProduct_equiv_trivialVectorBundle
    (R : Type u) [CommRing R] (n : ℕ)
    (Y : StackOver (Spec (CommRingCat.of R)))
    (hY : IsDeligneMumford Y.X) :
    let P := StackOver.twoFibreProduct (toBaseHomL (affineSpaceStack R n)) (toBaseHomL Y)
    ∃ (E : StackFiniteLocallyFreeModule Y.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY n E)
      (e : StackOver.Hom P ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩),
      e.left.IsFiberwiseEquiv ∧
      e.left.vcomp bundle.proj =
        (StackOver.twoFibreProductSnd (toBaseHomL (affineSpaceStack R n)) (toBaseHomL Y)).left := by
  intro P
  obtain ⟨E, hrank, ⟨hlim⟩⟩ := exists_trivialRankModule_limit Y.X n
  obtain ⟨bundle, _⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec Y.X hY n E hrank
  obtain ⟨eSec⟩ := trivialSectionsIso Y.X n E hlim
  obtain ⟨e, he, hproj⟩ := exists_affineProduct_equiv_bundleSectionStack R n Y E eSec
  exact ⟨E, bundle, e, he, hproj⟩

end HodgeAtoms.Stack
