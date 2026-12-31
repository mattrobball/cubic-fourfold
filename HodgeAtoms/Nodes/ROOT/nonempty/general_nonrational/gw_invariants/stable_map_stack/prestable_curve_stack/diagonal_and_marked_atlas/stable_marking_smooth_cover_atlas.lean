module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_glue_strong_trans
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».exists_extra_markings_stabilizing_geometric_curve
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_smooth_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_fiber_model»
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Blowup
import TauCeti.AlgebraicGeometry.Blowup.Modification
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- The stable marking charts cover smoothly and assemble to a locally finitely presented atlas. -/
@[blueprint "stable_marking_smooth_cover_atlas"]
theorem stableMarkingSmoothCoverAtlas (S : Scheme.{u}) (n : ℕ) :
    let F := prestableCurveStack n S
    let I := {m : ℕ // 3 ≤ n + m}
    ∀ (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hS : F.IsStack (Scheme.fppfTopology.over S)),
      let B := StackOver.ofSlice F hG hS
      ∀ (M : I → Over S)
        (q : ∀ m, StackInGroupoids.Hom (schemeStack (M m).left) B.X),
        (∀ m, LocallyOfFinitePresentation (M m).hom ∧
          homOfStrongTrans ((q m).vcomp B.toBase) = yoneda.map (M m).hom ∧
          ∃ U : universalStableMarkedCurve (M m) (n + m.val),
            let D := (markedCurveFamilies n).obj ⟨op (M m).left⟩
            let z := ((q m).app ⟨op (M m).left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((M m).left ⟶ (M m).left)) from ⟨⟨𝟙 _⟩⟩)
            let z' : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
              (SliceExtension.base_eq z).symm ▸ z.1.fiber
            let C := ((ShrinkHoms.inverse D).obj z').obj.of
            ∃ e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj,
              e.hom ≫ C.space.hom.hom = yoneda.map U.family.obj.of.obj.curve.toBase ∧
              ∀ i : Fin n,
                yoneda.map (U.family.obj.of.obj.curve.marking (Fin.castAdd m.val i)) ≫ e.hom =
                  (C.marking i).hom) →
        (∀ (m : I) (T : Over S) (x : (markedCurveStack n).obj ⟨op T.left⟩),
          let D := (markedCurveFamilies n).obj ⟨op T.left⟩
          let C := ((ShrinkHoms.inverse D).obj x).obj.of
          ∃ t : StackInGroupoids.Hom (schemeStack T.left) B.X,
            Nonempty ((t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅
              SliceExtension.mk (F := F) T.hom x) ∧
            ∃ R : SpaceRep (q m) t,
              HoldsViaSome (@SmoothOfRelativeDimension m.val) R.toBase ∧
              HoldsViaSome @LocallyOfFinitePresentation R.toBase ∧
              ∃ (H : SchemePresheaf.{u}) (j : H ⟶ C.space.left.obj),
                IsAlgebraicSpace H ∧ (@IsOpenImmersion).presheaf j ∧
                (∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T.left, ∀ i : 𝒰.I₀,
                  ∃ (P : PointedPrestableFamily (𝒰.X i) n)
                    (a : yoneda.obj P.total ⟶ C.space.left.obj)
                    (b : yoneda.obj (↑P.toBase.smoothLocus : Scheme.{u}) ⟶ H),
                    IsPullback a (yoneda.map P.toBase) C.space.hom.hom (yoneda.map (𝒰.f i)) ∧
                    IsPullback b (yoneda.map P.toBase.smoothLocus.ι) j a) ∧
                -- The empty product in the slice is the test scheme itself.
                let smoothCurve := Over.mk (j ≫ C.space.hom.hom)
                let factors := fun _ : Fin m.val => smoothCurve
                let power := ∏ᶜ factors
                ∃ k : R.space ⟶ power.left,
                  k ≫ power.hom = R.toBase ∧ (@IsOpenImmersion).presheaf k ∧
                  ∀ (V : Over T.left) (v : (Over.post yoneda).obj V ⟶ power),
                    (∃ z : yoneda.obj V.left ⟶ R.space, z ≫ k = v.left) ↔
                    -- A pointed prestable extension supplies disjoint smooth markings.
                    let C' := C.pullback V.hom
                    ∃ (E : MarkedCurveFamily V.left (n + m.val)) (e : E.space ≅ C'.space),
                      E.IsStable ∧
                      (∀ i : Fin n,
                        E.marking (Fin.castAdd m.val i) ≫ e.hom.left = C'.marking i) ∧
                      ∀ i : Fin m.val,
                        (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
                          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom =
                            v.left ≫ (Pi.π factors i).left ≫ j) →
        (∀ (T : Scheme.{u}) (x : B.X.toSchPseudofunctor.obj ⟨op T⟩),
          ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Smooth) T, ∀ i : 𝒰.I₀,
            ∃ (m : I) (a : 𝒰.X i ⟶ (M m).left),
              Nonempty (((q m).app ⟨op (𝒰.X i)⟩).toFunctor.obj ⟨⟨a⟩⟩ ≅
                (B.X.toSchPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.obj x)) ∧
        ∃ (A : SmoothAtlas B.X.toSchPseudofunctor) (e : (∐ fun m => (M m).left) ≅ A.U),
          (∀ m,
            let ι := Sigma.ι (fun j => (M j).left) m ≫ e.hom
            Nonempty
              ((A.map.app ⟨op (M m).left⟩).toFunctor.obj ⟨⟨ι⟩⟩ ≅
                ((q m).app ⟨op (M m).left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩)) ∧
          LocallyOfFinitePresentation (yoneda.preimage (homOfStrongTrans (A.map.vcomp B.toBase))) := by
  classical
  dsimp only
  intro hG hS M q hM hFib
  let F := prestableCurveStack n S
  let I := {m : ℕ // 3 ≤ n + m}
  let B := StackOver.ofSlice F hG hS
  -- Step 1: Each q m is representable by algebraic spaces with smooth projections.
  have hSmooth : ∀ m : I, IsRepresentableWith (HoldsViaSome @Smooth) (q m) := by
    intro m
    rw [isRepresentableWith_iff]
    refine ⟨fun b => (schemeStack (M m).left).isGroupoid b, fun b => B.X.isGroupoid b, ?_⟩
    intro T t'
    let xB : B.X.toSchPseudofunctor.obj ⟨op T⟩ :=
      (t'.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let g : T ⟶ S := SliceExtension.g xB
    let x : F.obj ⟨op (Over.mk g)⟩ :=
      (SliceExtension.base_eq xB).symm ▸ xB.1.fiber
    obtain ⟨t, ⟨ht⟩, R, hRsm, _⟩ := hFib m (Over.mk g) x
    have hη : SliceExtension.mk (F := F) g x = xB := SliceExtension.mk_eta xB
    let tHom : (schemeStack T).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := t
    let qmHom : (schemeStack (M m).left).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := q m
    let σ₀ : tHom ≅ t' :=
      (StackInGroupoids.yonedaEquiv T B.X).fullyFaithfulFunctor.preimageIso
        (ht ≪≫ eqToIso hη)
    let ρ : qmHom ≫ 𝟙 B.X.toSchPseudofunctor ≅ qmHom := Bicategory.rightUnitor qmHom
    let σ : tHom ≫ 𝟙 B.X.toSchPseudofunctor ≅ t' := Bicategory.rightUnitor tHom ≪≫ σ₀
    let R' : SpaceRep (q m) t' :=
      spaceRep_transport ρ σ (fun _ => Functor.FullyFaithful.id _) R
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hRsm
    refine ⟨R', (holdsViaSome_iff_exists R'.toBase).mpr ⟨π, ?_⟩⟩
    exact @SmoothOfRelativeDimension.smooth _ _ _ _ hπ
  -- Step 2: Every n-pointed prestable curve over an algebraically closed field admits
  -- m extra markings (with 3 ≤ n + m) making it stable.
  have hStab : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (P : PointedPrestableFamily (Spec (.of K)) n),
      ∃ (m : I) (P' : PointedPrestableFamily (Spec (.of K)) (n + m.val))
        (e : P'.total ≅ P.total),
        e.hom ≫ P.toBase = P'.toBase ∧
        (∀ i : Fin n, P'.marking (Fin.castAdd m.val i) ≫ e.hom = P.marking i) ∧
        PrestableMap.IsStableMap (q := 𝟙 (Spec (.of K)))
          ⟨P', P'.toBase, Category.comp_id _⟩ := by
    intro K _ _ P
    obtain ⟨m, hm, P', ⟨e⟩, hst⟩ := exists_extra_markings_stabilizing_geometric_curve K n P
    exact ⟨⟨m, hm⟩, P',
      { hom := e.hom.hom
        inv := e.inv.hom
        hom_inv_id := congrArg PointedPrestableFamily.Hom.hom e.hom_inv_id
        inv_hom_id := congrArg PointedPrestableFamily.Hom.hom e.inv_hom_id },
      e.hom.hom_comp_toBase, e.hom.marking_comp_hom, hst⟩
  -- Step 3: The family {q m} is jointly surjective on geometric points.
  have hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x : B.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      ∃ (m : I) (a : Spec (CommRingCat.of K) ⟶ (M m).left),
        Nonempty (((q m).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ (M m).left)) from ⟨⟨a⟩⟩) ≅
            x) := by
    intro K _ _ xB
    let g : Spec (.of K) ⟶ S := SliceExtension.g xB
    let x : F.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq xB).symm ▸ xB.1.fiber
    let D := (markedCurveFamilies n).obj ⟨op (Spec (.of K))⟩
    let C : MarkedCurveFamily (Spec (.of K)) n := ((ShrinkHoms.inverse D).obj x).obj.of
    obtain ⟨P, ePull, hePull, hmPull⟩ :=
      MarkedCurveFamily.geometricFiber_scheme_model C K (𝟙 (Spec (.of K)))
    obtain ⟨m, P', eP, heP_base, heP_mark, hP'_stab⟩ := hStab K P
    obtain ⟨t, ⟨ht⟩, R, _hRsm, _hRlfp, H, j, _hHsp, _hjOpen, ⟨𝒰m, h𝒰m⟩, k, hk_base, _hkOpen, hk_iff⟩ :=
      hFib m (Over.mk g) x
    -- Choose a section of the étale cover 𝒰m of Spec K.
    have : Scheme.JointlySurjective Scheme.etalePrecoverage :=
      Scheme.instJointlySurjectivePrecoverage (P := @Etale)
    obtain ⟨idx, y0, -⟩ := Scheme.Cover.exists_eq 𝒰m (default : Spec (.of K))
    have : Etale (𝒰m.f idx) := 𝒰m.map_prop idx
    have : JacobsonSpace (Over.mk g).left := inferInstanceAs (JacobsonSpace (Spec (.of K)))
    have : JacobsonSpace (𝒰m.X idx) :=
      LocallyOfFiniteType.jacobsonSpace (𝒰m.f idx)
    obtain ⟨w, -, hw⟩ :=
      nonempty_inter_closedPoints (X := 𝒰m.X idx) (Z := Set.univ) ⟨y0, trivial⟩
        isClosed_univ.isLocallyClosed
    let si : Spec (.of K) ⟶ 𝒰m.X idx := pointOfClosedPoint (𝒰m.f idx) w hw
    have hsi : si ≫ 𝒰m.f idx = 𝟙 (Spec (.of K)) := pointOfClosedPoint_comp (𝒰m.f idx) w hw
    have : Etale si := by
      have : Etale (si ≫ 𝒰m.f idx) := by rw [hsi]; infer_instance
      exact Etale.of_comp si (𝒰m.f idx)
    have : Mono si := mono_of_mono_fac hsi
    have : IsOpenImmersion si := IsOpenImmersion.of_flat_of_mono si
    obtain ⟨Pm, am, bm, hpb_a, hpb_b⟩ := h𝒰m idx
    let Q := Pm.pullback si
    let aQ : yoneda.obj Q.total ⟶ C.space.left.obj :=
      yoneda.map (Limits.pullback.fst Pm.toBase si) ≫ am
    have hpb_Q : IsPullback aQ (yoneda.map Q.toBase) C.space.hom.hom
        (𝟙 (AlgSpace.ofScheme.obj (Spec (.of K))).obj) := by
      have h1 : IsPullback (yoneda.map (Limits.pullback.fst Pm.toBase si)) (yoneda.map Q.toBase)
          (yoneda.map Pm.toBase) (yoneda.map si) :=
        (IsPullback.of_hasPullback Pm.toBase si).map yoneda
      have h2 : IsPullback aQ (yoneda.map Q.toBase) C.space.hom.hom
          (yoneda.map si ≫ yoneda.map (𝒰m.f idx)) := h1.paste_horiz hpb_a
      have hcomp : yoneda.map si ≫ yoneda.map (𝒰m.f idx) =
          𝟙 (AlgSpace.ofScheme.obj (Spec (.of K))).obj :=
        (yoneda.map_comp si (𝒰m.f idx)).symm.trans ((congrArg yoneda.map hsi).trans (yoneda.map_id _))
      exact hcomp ▸ h2
    have : IsIso aQ := hpb_Q.isIso_fst_of_isIso (inst := IsIso.id _)
    -- Compare P'.total with Q.total over Spec K.
    let eC' : yoneda.obj P'.total ≅ (C.pullback (𝟙 (Spec (.of K)))).space.left.obj :=
      yoneda.mapIso eP ≪≫ ePull
    have heC'_base : eC'.hom ≫ (C.pullback (𝟙 (Spec (.of K)))).space.hom.hom =
        yoneda.map P'.toBase :=
      (Category.assoc (yoneda.map eP.hom) ePull.hom _).trans <|
        (congrArg (yoneda.map eP.hom ≫ ·) hePull).trans <|
          (yoneda.map_comp eP.hom P.toBase).symm.trans (congrArg yoneda.map heP_base)
    let pFst : (C.pullback (𝟙 (Spec (.of K)))).space.left.obj ⟶ C.space.left.obj :=
      Limits.pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (𝟙 (Spec (.of K)))).hom
    have : IsIso (AlgSpace.ofScheme.map (𝟙 (Spec (.of K)))).hom := by
      change IsIso (yoneda.map (𝟙 (Spec (.of K))))
      rw [yoneda.map_id]; infer_instance
    have : IsIso pFst := (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
    let eP' : yoneda.obj P'.total ≅ C.space.left.obj := eC' ≪≫ asIso pFst
    let ψ : P'.total ≅ Q.total := Yoneda.fullyFaithful.preimageIso (eP' ≪≫ (asIso aQ).symm)
    have hψ_hom : yoneda.map ψ.hom ≫ aQ = eP'.hom := by
      dsimp only [ψ]
      rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
      simp [asIso_inv]
    have heP'_base : eP'.hom ≫ C.space.hom.hom = yoneda.map P'.toBase := by
      have hcond : pFst ≫ C.space.hom.hom =
          (C.pullback (𝟙 (Spec (.of K)))).space.hom.hom ≫
            (AlgSpace.ofScheme.map (𝟙 (Spec (.of K)))).hom :=
        Limits.pullback.condition
      have hid : (AlgSpace.ofScheme.map (𝟙 (Spec (.of K)))).hom =
          𝟙 (AlgSpace.ofScheme.obj (Spec (.of K))).obj := yoneda.map_id _
      have h1 : eP'.hom ≫ C.space.hom.hom = eC'.hom ≫ (pFst ≫ C.space.hom.hom) := by
        dsimp only [eP']; rw [Iso.trans_hom, asIso_hom, Category.assoc]
      have h2 : eC'.hom ≫ (pFst ≫ C.space.hom.hom) =
          eC'.hom ≫ ((C.pullback (𝟙 (Spec (.of K)))).space.hom.hom ≫
            𝟙 (AlgSpace.ofScheme.obj (Spec (.of K))).obj) := by
        rw [hcond, hid]
      exact h1.trans (h2.trans ((congrArg (eC'.hom ≫ ·) (Category.comp_id _)).trans heC'_base))
    have hψ_base : ψ.hom ≫ Q.toBase = P'.toBase := by
      apply yoneda.map_injective
      have h1 : aQ ≫ C.space.hom.hom = yoneda.map Q.toBase :=
        hpb_Q.w.trans (Category.comp_id _)
      exact (yoneda.map_comp ψ.hom Q.toBase).trans <|
        (congrArg (yoneda.map ψ.hom ≫ ·) h1.symm).trans <|
          (Category.assoc (yoneda.map ψ.hom) aQ C.space.hom.hom).symm.trans <|
            (congrArg (· ≫ C.space.hom.hom) hψ_hom).trans heP'_base
    -- The map φ : P'.total ⟶ Pm.total is an open immersion carrying smooth points to smooth points.
    let φ : P'.total ⟶ Pm.total := ψ.hom ≫ Limits.pullback.fst Pm.toBase si
    have hfstOpen : IsOpenImmersion (Limits.pullback.fst Pm.toBase si) :=
      MorphismProperty.pullback_fst (P := @IsOpenImmersion) Pm.toBase si ‹IsOpenImmersion si›
    have : IsOpenImmersion φ := @IsOpenImmersion.comp _ _ _ _ _ inferInstance hfstOpen
    have hφ_smooth : ∀ r : Fin m.val,
        φ (P'.marking (Fin.natAdd n r) default) ∈ Pm.toBase.smoothLocus := by
      intro r
      let Uopen : Pm.total.Opens := (P'.toBase.smoothLocus.ι ≫ φ).opensRange
      have hUsm : Smooth (Uopen.ι ≫ Pm.toBase) := by
        have hcomp : (P'.toBase.smoothLocus.ι ≫ φ) ≫ Pm.toBase =
            (P'.toBase.smoothLocus.ι ≫ P'.toBase) ≫ si := by
          calc (P'.toBase.smoothLocus.ι ≫ φ) ≫ Pm.toBase
              = P'.toBase.smoothLocus.ι ≫ ψ.hom ≫ (Limits.pullback.fst Pm.toBase si ≫ Pm.toBase) :=
                (Category.assoc P'.toBase.smoothLocus.ι φ Pm.toBase).trans
                  (congrArg (P'.toBase.smoothLocus.ι ≫ ·)
                    (Category.assoc ψ.hom (Limits.pullback.fst Pm.toBase si) Pm.toBase))
            _ = P'.toBase.smoothLocus.ι ≫ ψ.hom ≫ (Q.toBase ≫ si) :=
                congrArg (fun f => P'.toBase.smoothLocus.ι ≫ ψ.hom ≫ f)
                  (Limits.pullback.condition (f := Pm.toBase) (g := si))
            _ = (P'.toBase.smoothLocus.ι ≫ P'.toBase) ≫ si := by
                rw [← Category.assoc ψ.hom, hψ_base, Category.assoc]
        have : Smooth ((P'.toBase.smoothLocus.ι ≫ φ) ≫ Pm.toBase) := by
          rw [hcomp]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
        have : IsOpenImmersion (P'.toBase.smoothLocus.ι ≫ φ) := IsOpenImmersion.comp _ _
        let eU := IsOpenImmersion.isoOfRangeEq (P'.toBase.smoothLocus.ι ≫ φ) Uopen.ι
          (by simp [Uopen])
        have heU : Uopen.ι ≫ Pm.toBase =
            eU.inv ≫ ((P'.toBase.smoothLocus.ι ≫ φ) ≫ Pm.toBase) := by
          rw [← Category.assoc]
          exact congrArg (· ≫ Pm.toBase)
            (IsOpenImmersion.isoOfRangeEq_inv_fac (P'.toBase.smoothLocus.ι ≫ φ) Uopen.ι
              (by simp [Uopen])).symm
        rw [heU]
        exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
      have hle : Uopen ≤ Pm.toBase.smoothLocus :=
        (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus Pm.toBase Uopen).mp hUsm
      apply hle
      have hmem : P'.marking (Fin.natAdd n r) default ∈ P'.toBase.smoothLocus :=
        P'.range_marking_subset_smoothLocus (Fin.natAdd n r) ⟨default, rfl⟩
      exact ⟨⟨P'.marking (Fin.natAdd n r) default, hmem⟩, rfl⟩
    -- Lift the extra markings to H and form the tuple v : V ⟶ power.
    let V : Over (Spec (.of K)) := Over.mk (𝟙 (Spec (.of K)))
    let smoothCurve : Over (yoneda.obj (Spec (.of K))) := Over.mk (j ≫ C.space.hom.hom)
    let factors : Fin m.val → Over (yoneda.obj (Spec (.of K))) := fun _ => smoothCurve
    let power := ∏ᶜ factors
    let liftSm : ∀ r : Fin m.val, Spec (.of K) ⟶ (↑Pm.toBase.smoothLocus : Scheme.{u}) :=
      fun r => IsOpenImmersion.lift Pm.toBase.smoothLocus.ι (P'.marking (Fin.natAdd n r) ≫ φ)
        (by
          rintro _ ⟨t, rfl⟩
          have ht : t = default := Subsingleton.elim _ _
          subst ht
          rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.comp_apply]
          exact hφ_smooth r)
    have hliftSm_fac : ∀ r : Fin m.val,
        liftSm r ≫ Pm.toBase.smoothLocus.ι = P'.marking (Fin.natAdd n r) ≫ φ :=
      fun r => IsOpenImmersion.lift_fac _ _ _
    have hφa : yoneda.map φ ≫ am = eP'.hom := by
      dsimp only [φ]
      rw [yoneda.map_comp ψ.hom (Limits.pullback.fst Pm.toBase si), Category.assoc]
      exact hψ_hom
    let vComp : ∀ r : Fin m.val, (Over.post yoneda).obj V ⟶ smoothCurve := fun r =>
      Over.homMk (yoneda.map (liftSm r) ≫ bm) (by
        change (yoneda.map (liftSm r) ≫ bm) ≫ j ≫ C.space.hom.hom = yoneda.map (𝟙 _)
        have h1 : (yoneda.map (liftSm r) ≫ bm) ≫ j ≫ C.space.hom.hom =
            yoneda.map (liftSm r) ≫ (bm ≫ j) ≫ C.space.hom.hom := by
          simp only [Category.assoc]
        have h2 : yoneda.map (liftSm r) ≫ (bm ≫ j) ≫ C.space.hom.hom =
            (yoneda.map (liftSm r) ≫ yoneda.map Pm.toBase.smoothLocus.ι) ≫ am ≫ C.space.hom.hom := by
          rw [hpb_b.w]; simp only [Category.assoc]
        have h3 : (yoneda.map (liftSm r) ≫ yoneda.map Pm.toBase.smoothLocus.ι) ≫ am ≫ C.space.hom.hom =
            yoneda.map (P'.marking (Fin.natAdd n r)) ≫ (yoneda.map φ ≫ am) ≫ C.space.hom.hom := by
          rw [← yoneda.map_comp, hliftSm_fac r, yoneda.map_comp]; simp only [Category.assoc]
        have h4 : yoneda.map (P'.marking (Fin.natAdd n r)) ≫ (yoneda.map φ ≫ am) ≫ C.space.hom.hom =
            yoneda.map (P'.marking (Fin.natAdd n r)) ≫ yoneda.map P'.toBase :=
          congrArg (yoneda.map (P'.marking (Fin.natAdd n r)) ≫ ·)
            ((congrArg (· ≫ C.space.hom.hom) hφa).trans heP'_base)
        exact h1.trans <| h2.trans <| h3.trans <| h4.trans <|
          (yoneda.map_comp (P'.marking (Fin.natAdd n r)) P'.toBase).symm.trans
            (congrArg yoneda.map (P'.marking_comp_toBase _)))
    let v : (Over.post yoneda).obj V ⟶ power := Limits.Pi.lift vComp
    have hv_spec : ∃ z : yoneda.obj V.left ⟶ R.space, z ≫ k = v.left := by
      rw [hk_iff V v]
      let E : MarkedCurveFamily V.left (n + m.val) := MarkedCurveFamily.ofPointed P'
      let eE : E.space ≅ (C.pullback V.hom).space :=
        Over.isoMk (ObjectProperty.isoMk _ eC') (by
          apply ObjectProperty.hom_ext
          exact heC'_base)
      refine ⟨E, eE, ?_, ?_, ?_⟩
      · -- E.IsStable
        rw [MarkedCurveFamily.isStable_def]
        intro L _ _ sL
        dsimp only
        intro Q_L eL ⟨heL_base, heL_mark⟩
        let ePB := MarkedCurveFamily.ofPointedPullbackIso sL P'
        have hhom_inv : (eL.hom ≫ ePB.inv.1.left.hom) ≫ (ePB.hom.1.left.hom ≫ eL.inv) = 𝟙 _ := by
          rw [Category.assoc, ← Category.assoc ePB.inv.1.left.hom,
            ← MarkedCurveFamily.comp_left_hom, Iso.inv_hom_id, MarkedCurveFamily.id_left_hom,
            Category.id_comp, Iso.hom_inv_id]
        have hinv_hom : (ePB.hom.1.left.hom ≫ eL.inv) ≫ (eL.hom ≫ ePB.inv.1.left.hom) = 𝟙 _ := by
          rw [Category.assoc, ← Category.assoc eL.inv, Iso.inv_hom_id, Category.id_comp,
            ← MarkedCurveFamily.comp_left_hom, Iso.hom_inv_id, MarkedCurveFamily.id_left_hom]
        let eTot : yoneda.obj Q_L.total ≅ yoneda.obj (P'.pullback sL).total :=
          { hom := eL.hom ≫ ePB.inv.1.left.hom
            inv := ePB.hom.1.left.hom ≫ eL.inv
            hom_inv_id := hhom_inv
            inv_hom_id := hinv_hom }
        let eSch : Q_L.total ≅ (P'.pullback sL).total := Yoneda.fullyFaithful.preimageIso eTot
        have heSch_hom : yoneda.map eSch.hom = eL.hom ≫ ePB.inv.1.left.hom := by
          dsimp only [eSch]
          rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
          rfl
        have heSch_base : eSch.hom ≫ (P'.pullback sL).toBase = Q_L.toBase := by
          apply yoneda.map_injective
          rw [Functor.map_comp, heSch_hom]
          change (eL.hom ≫ ePB.inv.1.left.hom) ≫
            (MarkedCurveFamily.ofPointed (P'.pullback sL)).space.hom.hom =
            yoneda.map Q_L.toBase
          rw [Category.assoc]
          have hw : ePB.inv.1.left.hom ≫
              (MarkedCurveFamily.ofPointed (P'.pullback sL)).space.hom.hom =
              (E.pullback sL).space.hom.hom := congrArg InducedCategory.Hom.hom ePB.inv.1.w
          rw [hw, heL_base]
        have heSch_mark : ∀ i, Q_L.marking i ≫ eSch.hom = (P'.pullback sL).marking i := by
          intro i
          apply yoneda.map_injective
          rw [Functor.map_comp, heSch_hom]
          change yoneda.map (Q_L.marking i) ≫ (eL.hom ≫ ePB.inv.1.left.hom) =
            ((MarkedCurveFamily.ofPointed (P'.pullback sL)).marking i).hom
          rw [← Category.assoc, heL_mark i]
          exact congrArg InducedCategory.Hom.hom (ePB.inv.2 i)
        let eCurve : Q_L ≅ P'.pullback sL :=
          PointedPrestableFamily.isoMk eSch heSch_base heSch_mark
        have hQL_fib : (PrestableMap.const Q_L (𝟙 _) (Category.id_comp _)).IsStableFiber := by
          have hP'L : ((⟨P', P'.toBase, Category.comp_id _⟩ :
              PrestableMap (𝟙 (Spec (.of K))) (n + m.val)).pullback sL).IsStableFiber :=
            (PrestableMap.isStableMap_iff _).mp hP'_stab L sL
          let σL : Spec (.of L) ⟶ Limits.pullback (𝟙 (Spec (.of K))) sL :=
            Limits.pullback.lift sL (𝟙 _) (by simp)
          have hP'L_eq : (⟨P', P'.toBase, Category.comp_id _⟩ :
              PrestableMap (𝟙 (Spec (.of K))) (n + m.val)).pullback sL =
              PrestableMap.const (P'.pullback sL) σL (Limits.pullback.lift_snd _ _ _) := by
            show PrestableMap.mk (P'.pullback sL) _ _ = PrestableMap.mk (P'.pullback sL) _ _
            congr 1
            apply Limits.pullback.hom_ext
            · change Limits.pullback.lift (Limits.pullback.fst P'.toBase sL ≫ P'.toBase)
                  (Limits.pullback.snd P'.toBase sL) _ ≫ Limits.pullback.fst (𝟙 (Spec (.of K))) sL =
                (Limits.pullback.snd P'.toBase sL ≫ σL) ≫ Limits.pullback.fst (𝟙 (Spec (.of K))) sL
              rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst]
              exact Limits.pullback.condition (f := P'.toBase) (g := sL)
            · change Limits.pullback.lift (Limits.pullback.fst P'.toBase sL ≫ P'.toBase)
                  (Limits.pullback.snd P'.toBase sL) _ ≫ Limits.pullback.snd (𝟙 (Spec (.of K))) sL =
                (Limits.pullback.snd P'.toBase sL ≫ σL) ≫ Limits.pullback.snd (𝟙 (Spec (.of K))) sL
              rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd, Category.comp_id]
          rw [hP'L_eq, PrestableMap.isStableFiber_const_iff] at hP'L
          have hIsoMap : PrestableMap.const Q_L (𝟙 _) (Category.id_comp _) ≅
              PrestableMap.const (P'.pullback sL) (𝟙 _) (Category.id_comp _) :=
            PrestableMap.isoMk eCurve (by
              simp only [PrestableMap.const_map, Category.comp_id]
              exact eCurve.hom.hom_comp_toBase)
          rw [PrestableMap.isStableFiber_iff_of_iso hIsoMap, PrestableMap.isStableFiber_const_iff]
          exact hP'L
        rw [PrestableMap.isStableMap_iff]
        intro Ω _ _ u
        let : Algebra L Ω := (Spec.preimage u).hom.toAlgebra
        have hu : u = Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := by
          have hhom : CommRingCat.ofHom (algebraMap L Ω) = Spec.preimage u := by
            ext y; rfl
          rw [hhom, Spec.map_preimage]
        rw [hu, PrestableMap.isStableFiber_pullback_iff]
        have hconstQ : (⟨Q_L, Q_L.toBase, Category.comp_id _⟩ :
            PrestableMap (𝟙 (Spec (.of L))) (n + m.val)) =
            PrestableMap.const Q_L (𝟙 _) (Category.id_comp _) := by
          cases Q_L; simp [PrestableMap.const]
        rw [hconstQ]
        exact hQL_fib
      · intro i
        apply ObjectProperty.hom_ext
        change yoneda.map (P'.marking (Fin.castAdd m.val i)) ≫ eC'.hom =
          ((C.pullback (𝟙 (Spec (.of K)))).marking i).hom
        dsimp only [eC']
        rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
          ← yoneda.map_comp (P'.marking (Fin.castAdd m.val i)) eP.hom,
          heP_mark i, hmPull i]
      · intro r
        change (yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eC'.hom) ≫ pFst =
          v.left ≫ (Pi.π factors r).left ≫ j
        have h1 : (yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eC'.hom) ≫ pFst =
            yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eP'.hom := by
          change (yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eC'.hom) ≫ pFst =
            yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eC'.hom ≫ (asIso pFst).hom
          rw [asIso_hom, Category.assoc]
        rw [h1]
        have hvpi : v.left ≫ (Pi.π factors r).left = (vComp r).left :=
          congrArg CommaMorphism.left (Limits.Pi.lift_comp_π vComp r)
        rw [← Category.assoc v.left, hvpi]
        change yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eP'.hom =
          (yoneda.map (liftSm r) ≫ bm) ≫ j
        rw [Category.assoc, hpb_b.w, ← Category.assoc,
          ← yoneda.map_comp (liftSm r) Pm.toBase.smoothLocus.ι, hliftSm_fac r,
          yoneda.map_comp (P'.marking (Fin.natAdd n r)) φ, Category.assoc, hφa]
    obtain ⟨z, hz⟩ := hv_spec
    have hzBase : z ≫ R.toBase = yoneda.map (𝟙 (Spec (.of K))) := by
      have hcomp : z ≫ k ≫ power.hom = z ≫ R.toBase := congrArg (z ≫ ·) hk_base
      rw [← hcomp]
      change z ≫ k ≫ power.hom = yoneda.map (𝟙 (Spec (.of K)))
      rw [← Category.assoc z k power.hom, hz]
      exact v.w
    let zPt : R.space.obj (op (Spec (.of K))) := yonedaEquiv z
    let c := (R.equiv (op (Spec (.of K)))).obj ⟨⟨zPt⟩⟩
    let a : Spec (.of K) ⟶ (M m).left := c.fst.down.as
    have hcsnd : c.snd =
        (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from ⟨⟨𝟙 _⟩⟩) := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (op (Spec (.of K)))).injective ?_
      have h1 : R.toBase.app (op (Spec (.of K))) zPt =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (.of K)))
            (op (Spec (.of K))) c.snd :=
        SpaceRep.toBase_app R (op (Spec (.of K))) zPt
      rw [← h1]
      have h2 : R.toBase.app (op (Spec (.of K))) zPt = yonedaEquiv (z ≫ R.toBase) := by
        rw [yonedaEquiv_comp]; rfl
      rw [h2, hzBase]
      exact (yonedaEquiv_yoneda_map (𝟙 _)).trans rfl
    refine ⟨m, a, ⟨?_⟩⟩
    exact c.iso ≪≫ ((t.app ⟨op (Spec (.of K))⟩).toFunctor.mapIso (eqToIso hcsnd)) ≪≫
      ht ≪≫ eqToIso (SliceExtension.mk_eta xB)
  -- Step 4: Glue the charts on ∐ (M m).left into a SmoothAtlas A.
  obtain ⟨qσ, hcompat⟩ := coproduct_glueStrongTrans_of_summands B.X (fun m => (M m).left) q
  have hRep : ∀ m : I, IsRepresentableWith
      (HoldsViaSome (fun {U V : Scheme.{u}} (_ : U ⟶ V) => True)) (q m) := by
    intro m
    refine ⟨(hSmooth m).1, (hSmooth m).2.1, ?_⟩
    intro T t
    obtain ⟨R, π, _⟩ := (hSmooth m).2.2 T t
    exact ⟨R, π, trivial⟩
  let A : SmoothAtlas B.X.toSchPseudofunctor :=
    ⟨∐ fun m => (M m).left, qσ,
      coproduct_smoothRep_of_summands B.X (fun m => (M m).left) q qσ hcompat hSmooth,
      coproduct_surjRep_of_summands B.X (fun m => (M m).left) q qσ hcompat hRep hSurj⟩
  -- Helper: evaluate schemeStackMap on a point.
  have hSchemeStackMap_app : ∀ {U V W : Scheme.{u}} (ι : U ⟶ V) (f : W ⟶ U),
      ((HodgeAtoms.schemeStackMap ι).app ⟨op W⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨f⟩⟩) =
        (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨f ≫ ι⟩⟩) := by
    intro U V W ι f
    rw [HodgeAtoms.schemeStackMap_def]
    refine (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective ?_
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map ι) (show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨f⟩⟩)
  -- Step 5: Check smooth cover lifting (Conjunct 1) and LFP / summand restriction (Conjunct 2).
  constructor
  · intro T x
    let t : StackInGroupoids.Hom (schemeStack T) B.X :=
      (StackInGroupoids.yonedaEquiv T B.X).inverse.obj x
    let htx : (t.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅ x :=
      (StackInGroupoids.yonedaEquiv T B.X).counitIso.app x
    have hSmoothT : ∀ m : I,
        ∃ (R : SpaceRep (q m) t) (π : EtalePresentation R.space),
          Smooth (yoneda.preimage (π.a ≫ R.toBase)) := by
      intro m
      obtain ⟨R, hR⟩ := ((isRepresentableWith_iff (q m)).mp (hSmooth m)).2.2 T t
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
      exact ⟨R, π, hπ⟩
    choose Rm πm hfm using hSmoothT
    let fm : ∀ m : I, (πm m).U ⟶ T := fun m => yoneda.preimage ((πm m).a ≫ (Rm m).toBase)
    let E : PreZeroHypercover.{u} T :=
      { I₀ := ULift.{u} I
        X := fun i => (πm i.down).U
        f := fun i => fm i.down }
    have hE_mem : E.presieve₀ ∈ Scheme.precoverage @Smooth T := by
      refine (Scheme.ofArrows_mem_precoverage_iff (P := @Smooth)).mpr ⟨fun p => ?_, fun i => hfm i.down⟩
      let K : Type u := AlgebraicClosure (T.residueField p)
      let g : Spec (.of K) ⟶ T :=
        Spec.map (CommRingCat.ofHom (algebraMap (T.residueField p) K)) ≫
          T.fromSpecResidueField p
      have hgp : g default = p := by
        dsimp only [g]
        rw [Scheme.Hom.comp_apply]
        have hspec : (Spec.map (CommRingCat.ofHom (algebraMap (T.residueField p) K))) default =
            default := Subsingleton.elim _ _
        rw [hspec]
        exact T.fromSpecResidueField_apply p default
      obtain ⟨m, a, ⟨ha⟩⟩ := hSurj K ((B.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)
      have htg : (t.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ T)) from ⟨⟨g⟩⟩) ≅
          (B.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x :=
        ((Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ≪≫
          ((B.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso htx)
      let obj : CategoricalPullback
          ((q m).app ⟨op (Spec (.of K))⟩).toFunctor
          (t.app ⟨op (Spec (.of K))⟩).toFunctor :=
        { fst := ⟨⟨a⟩⟩
          snd := ⟨⟨g⟩⟩
          iso := ha ≪≫ htg.symm }
      have := (Rm m).isEquivalence (op (Spec (.of K)))
      let zPt : (Rm m).space.obj (op (Spec (.of K))) :=
        (((Rm m).equiv (op (Spec (.of K)))).objPreimage obj).down.as
      let zIso := ((Rm m).equiv (op (Spec (.of K)))).objObjPreimageIso obj
      have hzBase : (Rm m).toBase.app (op (Spec (.of K))) zPt = g := by
        rw [SpaceRep.toBase_app]
        exact Pseudofunctor.ofPresheaf.eq_of_hom zIso.hom.snd
      let z : yoneda.obj (Spec (.of K)) ⟶ (Rm m).space := yonedaEquiv.symm zPt
      have hz_comp : z ≫ (Rm m).toBase = yoneda.map g := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp]
        simpa only [z, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map] using hzBase
      let hrep := (πm m).isEtaleAtlas.relativelyRepresentable
      obtain ⟨w, hw⟩ := ((πm m).isEtaleAtlas.surjective_snd z).surj default
      let fstSch : hrep.pullback z ⟶ (πm m).U := yoneda.preimage (hrep.fst z)
      refine ⟨⟨m⟩, fstSch w, ?_⟩
      change fm m (fstSch w) = p
      have hcomm : fstSch ≫ fm m = hrep.snd z ≫ g := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage,
          ← Category.assoc, hrep.w, Category.assoc, hz_comp]
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, hw, hgp]
    let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Smooth) T := ⟨E, hE_mem⟩
    refine ⟨𝒰, fun i => ?_⟩
    let m : I := i.down
    let uPt : (Rm m).space.obj (op (πm m).U) := yonedaEquiv (πm m).a
    let c := ((Rm m).equiv (op (πm m).U)).obj ⟨⟨uPt⟩⟩
    let a : (πm m).U ⟶ (M m).left := c.fst.down.as
    have hcsnd : c.snd = (show ULift.{u + 1} (Discrete ((πm m).U ⟶ T)) from ⟨⟨fm m⟩⟩) := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (op (πm m).U)).injective ?_
      have h1 : (Rm m).toBase.app (op (πm m).U) uPt =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (πm m).U) c.snd :=
        SpaceRep.toBase_app (Rm m) (op (πm m).U) uPt
      rw [← h1]
      have h2 : (Rm m).toBase.app (op (πm m).U) uPt = yonedaEquiv ((πm m).a ≫ (Rm m).toBase) := by
        rw [yonedaEquiv_comp]
      rw [h2]
      dsimp only [fm]
      change yonedaEquiv ((πm m).a ≫ (Rm m).toBase) = yoneda.preimage ((πm m).a ≫ (Rm m).toBase)
      rw [← yonedaEquiv_yoneda_map (yoneda.preimage ((πm m).a ≫ (Rm m).toBase)),
        yoneda.map_preimage]
    have htf : (t.app ⟨op (πm m).U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete ((πm m).U ⟶ T)) from ⟨⟨fm m⟩⟩) ≅
        (B.X.toSchPseudofunctor.map (fm m).op.toLoc).toFunctor.obj x :=
      ((Cat.Hom.toNatIso (t.naturality (fm m).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ≪≫
        ((B.X.toSchPseudofunctor.map (fm m).op.toLoc).toFunctor.mapIso htx)
    refine ⟨m, a, ⟨?_⟩⟩
    exact c.iso ≪≫ ((t.app ⟨op (πm m).U⟩).toFunctor.mapIso (eqToIso hcsnd)) ≪≫ htf
  · refine ⟨A, Iso.refl _, ?_, ?_⟩
    · intro m
      obtain ⟨em⟩ := hcompat m
      have h1 : ((HodgeAtoms.schemeStackMap (Sigma.ι (fun j => (M j).left) m)).app
            ⟨op (M m).left⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete ((M m).left ⟶ (M m).left)) from ⟨⟨𝟙 _⟩⟩) =
          (show ULift.{u + 1} (Discrete ((M m).left ⟶ ∐ fun j => (M j).left)) from
            ⟨⟨Sigma.ι (fun j => (M j).left) m ≫ (Iso.refl _).hom⟩⟩) := by
        rw [hSchemeStackMap_app, Category.id_comp, Iso.refl_hom, Category.comp_id]
      exact ⟨((qσ.app ⟨op (M m).left⟩).toFunctor.mapIso (eqToIso h1.symm)) ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp em ⟨op (M m).left⟩)).app
          (show ULift.{u + 1} (Discrete ((M m).left ⟶ (M m).left)) from ⟨⟨𝟙 _⟩⟩))⟩
    · have hφ : yoneda.preimage (homOfStrongTrans (A.map.vcomp B.toBase)) =
          Limits.Sigma.desc (fun m => (M m).hom) := by
        apply Limits.Sigma.hom_ext
        intro m
        rw [Limits.Sigma.ι_comp_desc]
        apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_preimage, ← (hM m).2.1]
        obtain ⟨em⟩ := hcompat m
        ext U f
        change Pseudofunctor.ofPresheaf.objEquiv U
            ((B.toBase.app ⟨U⟩).toFunctor.obj
              ((qσ.app ⟨U⟩).toFunctor.obj ⟨⟨f ≫ Sigma.ι (fun j => (M j).left) m⟩⟩)) =
          Pseudofunctor.ofPresheaf.objEquiv U
            ((B.toBase.app ⟨U⟩).toFunctor.obj (((q m).app ⟨U⟩).toFunctor.obj ⟨⟨f⟩⟩))
        have hcomp_eq :
            ((HodgeAtoms.schemeStackMap (Sigma.ι (fun j => (M j).left) m)).app ⟨U⟩).toFunctor.obj
              ⟨⟨f⟩⟩ = ⟨⟨f ≫ Sigma.ι (fun j => (M j).left) m⟩⟩ :=
          hSchemeStackMap_app (Sigma.ι (fun j => (M j).left) m) f
        have hiso := (B.toBase.app ⟨U⟩).toFunctor.mapIso
          (((qσ.app ⟨U⟩).toFunctor.mapIso (eqToIso hcomp_eq.symm)) ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp em ⟨U⟩)).app ⟨⟨f⟩⟩))
        exact Pseudofunctor.ofPresheaf.eq_of_hom hiso.hom
      rw [hφ]
      have : ∀ m : I, LocallyOfFinitePresentation (M m).hom := fun m => (hM m).1
      exact AlgebraicGeometry.locallyOfFinitePresentation_sigmaDesc

end HodgeAtoms.Stack
