module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionAffineChart
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.invertible_hom_iso_locus
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.helpers_2
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The open complement of the hyperplane at infinity in `P = P_X(E ⊕ 𝒪_X)` is the total
space `V`, via the graph morphism `j : V → P` followed by the chart inclusion. -/
@[blueprint "projective_completion_chart_open_equiv"]
theorem projectiveCompletionChartOpenEquiv
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver (Spec (CommRingCat.of K)) := bundleTotalSpace (W := X) hX.1 bundle
    let P : StackOver (Spec (CommRingCat.of K)) :=
      (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let j : StackOver.Hom V P :=
      CategoryStruct.comp
        (X := StackOver.toOver V)
        (Y := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E bundle.rank_eq))
        (Z := StackOver.toOver P)
        (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle)
        (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq)
    ∀ (H : ClosedSubstack P.X),
      (∀ (T : Scheme.{u}) (x : P.X.toSchPseudofunctor.obj (.mk (Opposite.op T))),
        H.objects.prop (.mk (Opposite.op T)) x ↔
          projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq ⟨T, x⟩ = 0) →
      ∃ (eV : StackOver.Hom V (H.openComplement P).1),
        eV.left.IsFiberwiseEquiv ∧
        eV.left ≫ (H.openComplement P).2.left = j.left := by
  intro V P j H hH
  let hE := bundle.rank_eq
  let F := projectiveCompletionBundle X E
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX.1 F (r + 1) hF
  let U_chart := projectiveCompletionAffineChart X hX.1 E hE
  let incl := projectiveCompletionAffineChartIncl X hX.1 E hE
  let gmap := projectiveCompletionGraphMap X hX.1 E hE bundle
  -- Helper 1: For a field L, a morphism between invertible sheaves on Spec L is an iso iff nonzero.
  have isIso_iff_ne_zero_specField :
      ∀ {L : Type u} [Field L]
        {M N : (Spec (CommRingCat.of L)).Modules}
        [SheafOfModules.isInvertible (Spec (CommRingCat.of L)) M]
        [SheafOfModules.isInvertible (Spec (CommRingCat.of L)) N]
        (b : M ⟶ N), IsIso b ↔ b ≠ 0 := by
    intro L _ M N _ _ b
    let S := Spec (CommRingCat.of L)
    have htriv : ∀ (P : InvertibleSheaf S), Nonempty (P ≅ InvertibleSheaf.trivial S) := fun P =>
      (InvertibleSheaf.nonempty_iso_trivial_iff_free P).2 inferInstance
    obtain ⟨eM⟩ := htriv ⟨M, inferInstance⟩
    obtain ⟨eN⟩ := htriv ⟨N, inferInstance⟩
    let O := (InvertibleSheaf.trivial S).obj
    let eM' : M ≅ O := (SheafOfModules.isInvertible S).ι.mapIso eM
    let eN' : N ≅ O := (SheafOfModules.isInvertible S).ι.mapIso eN
    let φ : O ⟶ O := eM'.inv ≫ b ≫ eN'.hom
    let req : Γ(S, ⊤) ≃+* End O := Scheme.Modules.globalSectionsActionRingEquiv O
    let fL : Γ(S, ⊤) ≃+* L := (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv
    have hb_eq : b = eM'.hom ≫ φ ≫ eN'.inv := by simp [φ]
    have hne : b ≠ 0 ↔ φ ≠ 0 := by
      constructor
      · intro hb hφ; apply hb; simp [hb_eq, hφ]
      · intro hφ hb; apply hφ; simp [φ, hb]
    have hiso : IsIso b ↔ IsIso φ := by
      constructor
      · intro _; dsimp only [φ]; infer_instance
      · intro _; rw [hb_eq]; infer_instance
    rw [hiso, hne]
    let r : Γ(S, ⊤) := req.symm (End.of φ)
    have hφ_eq : φ = (req r).asHom := congrArg End.asHom (req.apply_symm_apply (End.of φ)).symm
    have hEnd_isUnit_iff : ∀ (ψ : O ⟶ O), IsUnit (End.of ψ) ↔ IsIso ψ := fun ψ =>
      ⟨fun ⟨u, hu⟩ => ⟨⟨u.inv.asHom,
          by have h := congrArg End.asHom u.inv_val; rw [End.mul_asHom, hu] at h; exact h,
          by have h := congrArg End.asHom u.val_inv; rw [End.mul_asHom, hu] at h; exact h⟩⟩,
       fun _ => ⟨⟨End.of ψ, End.of (inv ψ),
          by apply End.ext; rw [End.mul_asHom]; exact IsIso.inv_hom_id ψ,
          by apply End.ext; rw [End.mul_asHom]; exact IsIso.hom_inv_id ψ⟩, rfl⟩⟩
    have hr_ne : φ ≠ 0 ↔ r ≠ 0 := by
      constructor
      · intro hφ hr; apply hφ; rw [hφ_eq, hr, map_zero]; rfl
      · intro hr hφ; apply hr
        have : req r = 0 := by ext; rw [← hφ_eq, hφ]; rfl
        exact req.injective (this.trans (map_zero req).symm)
    rw [hr_ne]
    have hr_unit : r ≠ 0 ↔ IsUnit r := by
      constructor
      · intro hr
        have hfr : fL r ≠ 0 := (map_ne_zero_iff fL fL.injective).mpr hr
        have hu : IsUnit (fL r) := isUnit_iff_ne_zero.mpr hfr
        simpa using hu.map fL.symm.toRingHom
      · intro hu
        exact (map_ne_zero_iff fL fL.injective).mp (hu.map fL.toRingHom).ne_zero
    constructor
    · intro hφ_iso
      have hunit_end : IsUnit (End.of φ) := (hEnd_isUnit_iff φ).mpr hφ_iso
      have hunit_r : IsUnit r := by
        simpa [r] using hunit_end.map req.symm.toRingHom
      exact hr_unit.mpr hunit_r
    · intro hr
      have hunit_r : IsUnit r := hr_unit.mp hr
      have hunit_end : IsUnit (req r) := hunit_r.map req.toRingHom
      exact (hEnd_isUnit_iff φ).mp (by
        have : End.of φ = req r := End.ext hφ_eq
        rw [this]; exact hunit_end)
  -- Helper 2: Compatibility of projectiveCompletionBundle transition with biprod.snd.
  have bundle_trans_snd :
      ∀ {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x),
        (stackFiniteLocallyFree_trans F f).hom ≫
            (biprod.snd : F.pullback x' ⟶ (stackFiniteLocallyFree_unit X.X).pullback x') =
          (FiniteLocallyFreeSheaf.pullback f.base).map
              (biprod.snd : F.pullback x ⟶ (stackFiniteLocallyFree_unit X.X).pullback x) ≫
            (finiteLocallyFree_trivialPullbackIso f.base).hom := by
    intro x' x f
    have hF_tr : stackFiniteLocallyFree_trans F f =
        finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
            ((stackFiniteLocallyFree_unit X.X).pullback x) ≪≫
          biprod.mapIso (stackFiniteLocallyFree_trans E f)
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f) :=
      stackFiniteLocallyFree_trans_ofTrans _ _ _ _ f
    have hU_tr : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f =
        finiteLocallyFree_trivialPullbackIso f.base :=
      stackFiniteLocallyFree_trans_ofTrans _ (fun f => finiteLocallyFree_trivialPullbackIso f.base)
        (fun y => finiteLocallyFree_trivialPullbackIso_id y.base)
        (fun f g => finiteLocallyFree_trivialPullbackIso_comp f.base g.base) f
    rw [hF_tr]
    simp only [finiteLocallyFree_pullbackBiprodIso, Iso.trans_hom, Functor.mapBiprod_hom,
      biprod.mapIso_hom]
    have key : ∀ {C : Type (u + 1)} [Category.{u} C] [HasZeroMorphisms C] {Q A B A' B' : C}
        [HasBinaryBiproduct A B] [HasBinaryBiproduct A' B'] (a : Q ⟶ A) (b : Q ⟶ B)
        (g₁ : A ⟶ A') (g₂ : B ⟶ B'), (biprod.lift a b ≫ biprod.map g₁ g₂) ≫ biprod.snd = b ≫ g₂ := by
      intros; simp
    refine (key _ _ _ _).trans ?_
    rw [hU_tr]
    rfl
  -- Helper 3: Naturality of projectiveCompletionCoordAAtPoint along f : x' ⟶ x.
  have coordA_naturality :
      ∀ {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x)
        (s : (stackProjectiveBundleSections hX.1 F_et hF_et).obj (op x)),
        let s' := (stackProjectiveBundleSections hX.1 F_et hF_et).map f.op s
        let y := projectiveCompletionPointOfSection X hX.1 E hE x s
        let y' := projectiveCompletionPointOfSection X hX.1 E hE x' s'
        ∃ (eL : (Scheme.Modules.pullback f.base).obj
              ((projectiveCompletionTaut X hX.1 E hE).line.pullback y).obj ≅
              ((projectiveCompletionTaut X hX.1 E hE).line.pullback y').obj)
          (eO : (Scheme.Modules.pullback f.base).obj
              ((InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base)).obj ≅
              ((InvertibleSheaf.toFiniteLocallyFree y'.base).obj (InvertibleSheaf.trivial y'.base)).obj),
          (Scheme.Modules.pullback f.base).map (projectiveCompletionCoordAAtPoint X hX.1 E hE y) ≫ eO.hom =
            eL.hom ≫ projectiveCompletionCoordAAtPoint X hX.1 E hE y' := by
    intro x' x f s s' y y'
    obtain ⟨eL, htaut⟩ := projectiveCompletionTautInclAtPoint_naturality X hX.1 E hE f s
    have hsnd :
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫
          (stackFiniteLocallyFree_trans F f).hom.hom) ≫
          (biprod.snd : F.pullback x' ⟶ (stackFiniteLocallyFree_unit X.X).pullback x').hom =
        (Scheme.Modules.pullback f.base).map
          (biprod.snd : F.pullback x ⟶ (stackFiniteLocallyFree_unit X.X).pullback x).hom ≫
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
              ((stackFiniteLocallyFree_unit X.X).pullback x)).symm ≫
            (finiteLocallyFree_trivialPullbackIso f.base).hom.hom) := by
      have h : (stackFiniteLocallyFree_trans F f).hom.hom ≫
          (biprod.snd : F.pullback x' ⟶ (stackFiniteLocallyFree_unit X.X).pullback x').hom =
          ((FiniteLocallyFreeSheaf.pullback f.base).map
            (biprod.snd : F.pullback x ⟶ (stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
            (finiteLocallyFree_trivialPullbackIso f.base).hom.hom :=
        congrArg (fun φ => φ.hom) (bundle_trans_snd f)
      rw [FiniteLocallyFreeSheaf.pullback_map_hom] at h
      have eqToHom_sq : ∀ {C : Type (u + 1)} [Category.{u} C] {A A' B B' W Z : C}
          (e : A' = A) (e₂ : B' = B) (T : A' ⟶ W) (s : W ⟶ Z) (M : A ⟶ B) (R : B' ⟶ Z),
          T ≫ s = (eqToHom e ≫ M ≫ eqToHom e₂.symm) ≫ R →
          (eqToHom e.symm ≫ T) ≫ s = M ≫ eqToHom e₂.symm ≫ R := by
        intros _ _ _ _ _ _ _ _ e e₂ T s M R hh; subst e; subst e₂; simpa using hh
      exact eqToHom_sq _
        (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((stackFiniteLocallyFree_unit X.X).pullback x)) _ _ _ _ h
    let eO : (Scheme.Modules.pullback f.base).obj
        ((InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base)).obj ≅
        ((InvertibleSheaf.toFiniteLocallyFree y'.base).obj (InvertibleSheaf.trivial y'.base)).obj :=
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        ((stackFiniteLocallyFree_unit X.X).pullback x))).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
        (finiteLocallyFree_trivialPullbackIso f.base)
    refine ⟨eL, eO, ?_⟩
    change (Scheme.Modules.pullback f.base).map
        (tautologicalInclAtPoint X hX.1 F hF y ≫
          (biprod.snd : F.pullback x ⟶ (stackFiniteLocallyFree_unit X.X).pullback x).hom) ≫
        eO.hom =
      eL.hom ≫ tautologicalInclAtPoint X hX.1 F hF y' ≫
        (biprod.snd : F.pullback x' ⟶ (stackFiniteLocallyFree_unit X.X).pullback x').hom
    erw [Functor.map_comp, Category.assoc]
    have heO : eO.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((stackFiniteLocallyFree_unit X.X).pullback x)).symm ≫
        (finiteLocallyFree_trivialPullbackIso f.base).hom.hom := rfl
    rw [heO]
    erw [← hsnd]
    exact htaut =≫ (biprod.snd : F.pullback x' ⟶ (stackFiniteLocallyFree_unit X.X).pullback x').hom
  -- Helper 4: Transport of IsIso across a commutative square with iso vertical sides.
  have isIso_iff_of_square :
      ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {A B : C} {A' B' : D}
        (a : A ⟶ B) (a' : A' ⟶ B') (G : C ⥤ D) (eL : G.obj A ≅ A') (eO : G.obj B ≅ B'),
        G.map a ≫ eO.hom = eL.hom ≫ a' → (IsIso (G.map a) ↔ IsIso a') := by
    intro C D _ _ A B A' B' a a' G eL eO hcomm
    constructor
    · intro _
      have h' : a' = eL.inv ≫ G.map a ≫ eO.hom := by rw [hcomm]; simp
      rw [h']; infer_instance
    · intro _
      have h' : G.map a = eL.hom ≫ a' ≫ eO.inv := by rw [← reassoc_of% hcomm]; simp
      rw [h']; infer_instance
  -- Helper 5: Invertibility of the tautological line pullback.
  have taut_isInv :
      ∀ (y : P.X.toSchPseudofunctor.CoGrothendieck),
        SheafOfModules.isInvertible y.base
          ((projectiveCompletionTaut X hX.1 E hE).line.pullback y).obj := fun y => by
    change SheafOfModules.isInvertible _ (tautologicalLineObj X hX.1 F_et hF_et y).obj
    unfold tautologicalLineObj
    erw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact ((InvertibleSheaf.pullback _).obj (schemeTautologicalLine _)).property
  -- Helper 6: Membership in openComplementObjects ↔ projectiveCompletionInAffineChart!
  have mem_openComplement_iff :
      ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck)
        (s : (stackProjectiveBundleSections hX.1 F_et hF_et).obj (op x)),
        (H.openComplementObjects P.X).prop (.mk (op x.base))
          (projectiveCompletionPointOfSection X hX.1 E hE x s).fiber ↔
        projectiveCompletionInAffineChart X hX.1 E hE x s := by
    intro x s
    let y := projectiveCompletionPointOfSection X hX.1 E hE x s
    let a_y := projectiveCompletionCoordAAtPoint X hX.1 E hE y
    let Lp : InvertibleSheaf x.base :=
      ⟨((projectiveCompletionTaut X hX.1 E hE).line.pullback y).obj, taut_isInv y⟩
    obtain ⟨W, hW⟩ := invertibleSheaf_hom_to_trivial_isoLocus Lp a_y
    -- Rewrite openComplementObjects in terms of nonzero coordA at field-valued pullbacks.
    have hcomp_iff : (H.openComplementObjects P.X).prop (.mk (op x.base)) y.fiber ↔
        ∀ (L : Type u) [Field L] (f : Spec (CommRingCat.of L) ⟶ x.base),
          IsIso ((Scheme.Modules.pullback f).map a_y) := by
      constructor
      · intro h L _ f
        let φ := Pseudofunctor.CoGrothendieck.cartesianLift (F := X.X.toSchPseudofunctor) x.fiber f
        obtain ⟨eL, eO, hcomm⟩ := coordA_naturality φ s
        let x' : X.X.toSchPseudofunctor.CoGrothendieck :=
          ⟨Spec (CommRingCat.of L), (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x.fiber⟩
        let s' := (stackProjectiveBundleSections hX.1 F_et hF_et).map φ.op s
        let y' := projectiveCompletionPointOfSection X hX.1 E hE x' s'
        have hne : projectiveCompletionCoordAAtPoint X hX.1 E hE y' ≠ 0 := by
          intro hzero
          exact h L f ((hH (Spec (CommRingCat.of L)) _).2 hzero)
        have h_iso' : IsIso (projectiveCompletionCoordAAtPoint X hX.1 E hE y') := by
          have : SheafOfModules.isInvertible (Spec (CommRingCat.of L))
              ((projectiveCompletionTaut X hX.1 E hE).line.pullback y').obj := taut_isInv y'
          have : SheafOfModules.isInvertible (Spec (CommRingCat.of L))
              ((InvertibleSheaf.toFiniteLocallyFree y'.base).obj
                (InvertibleSheaf.trivial y'.base)).obj :=
            (InvertibleSheaf.trivial (Spec (CommRingCat.of L))).property
          exact (isIso_iff_ne_zero_specField _).2 hne
        exact (isIso_iff_of_square a_y _ _ eL eO hcomm).2 h_iso'
      · intro h L _ f hmem
        let φ := Pseudofunctor.CoGrothendieck.cartesianLift (F := X.X.toSchPseudofunctor) x.fiber f
        obtain ⟨eL, eO, hcomm⟩ := coordA_naturality φ s
        let x' : X.X.toSchPseudofunctor.CoGrothendieck :=
          ⟨Spec (CommRingCat.of L), (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x.fiber⟩
        let s' := (stackProjectiveBundleSections hX.1 F_et hF_et).map φ.op s
        let y' := projectiveCompletionPointOfSection X hX.1 E hE x' s'
        have h_iso' : IsIso (projectiveCompletionCoordAAtPoint X hX.1 E hE y') :=
          (isIso_iff_of_square a_y _ _ eL eO hcomm).1 (h L f)
        have hne : projectiveCompletionCoordAAtPoint X hX.1 E hE y' ≠ 0 := by
          have : SheafOfModules.isInvertible (Spec (CommRingCat.of L))
              ((projectiveCompletionTaut X hX.1 E hE).line.pullback y').obj := taut_isInv y'
          have : SheafOfModules.isInvertible (Spec (CommRingCat.of L))
              ((InvertibleSheaf.toFiniteLocallyFree y'.base).obj
                (InvertibleSheaf.trivial y'.base)).obj :=
            (InvertibleSheaf.trivial (Spec (CommRingCat.of L))).property
          exact (isIso_iff_ne_zero_specField _).1 h_iso'
        exact hne ((hH (Spec (CommRingCat.of L)) _).1 hmem)
    rw [hcomp_iff]
    constructor
    · intro h
      have hall : ∀ t : x.base, t ∈ (W : Set x.base) := fun t => by
        let f := x.base.fromSpecResidueField t
        have hf : Set.range f ⊆ (W : Set x.base) := (hW f).1 (h (x.base.residueField t) f)
        exact hf ⟨default, Scheme.fromSpecResidueField_apply t default⟩
      have h1 : IsIso ((Scheme.Modules.pullback (𝟙 x.base)).map a_y) :=
        (hW (𝟙 x.base)).2 (fun t _ => hall t)
      exact (isIso_iff_of_square a_y a_y (Scheme.Modules.pullback (𝟙 x.base))
        ((Scheme.Modules.pullbackId x.base).app _)
        ((Scheme.Modules.pullbackId x.base).app _)
        ((Scheme.Modules.pullbackId x.base).hom.naturality a_y)).1 h1
    · intro h L _ f
      have h1 : IsIso ((Scheme.Modules.pullback (𝟙 x.base)).map a_y) :=
        (isIso_iff_of_square a_y a_y (Scheme.Modules.pullback (𝟙 x.base))
          ((Scheme.Modules.pullbackId x.base).app _)
          ((Scheme.Modules.pullbackId x.base).app _)
          ((Scheme.Modules.pullbackId x.base).hom.naturality a_y)).2 h
      have hall : Set.range (𝟙 x.base) ⊆ (W : Set x.base) := (hW (𝟙 x.base)).1 h1
      exact (hW f).2 (fun t _ => hall ⟨t, rfl⟩)
  -- Helper 8: Factor j through H.openComplement P.
  have hfact : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : V.X.toSchPseudofunctor.obj T),
      (H.openComplementObjects P.X).prop T ((j.left.app T).toFunctor.obj w) := by
    intro T w
    let c := (gmap.left.app T).toFunctor.obj w
    have hmem : projectiveCompletionInAffineChart X hX.1 E hE ⟨T.as.unop, c.base⟩ c.fiber.down.as.1 :=
      c.fiber.down.as.2
    exact (mem_openComplement_iff ⟨T.as.unop, c.base⟩ c.fiber.down.as.1).2 hmem
  let ι := (H.openComplement P).2.left
  let eV_left : StackInGroupoids.Hom V.X (H.openComplement P).1.X :=
    IntegralSubstack.fullSubstackLift (H.openComplementObjects P.X)
      (H.openComplement_isStack P.X) j.left hfact
  have hcomp_eq : eV_left ≫ ι = j.left := by
    have hgen : ∀ {G Y : StackInGroupoids.{u}}
        (Q : Y.toSchPseudofunctor.ObjectProperty) [Q.IsClosedUnderMapObj]
        (hStack : Q.fullsubcategory.IsStack Scheme.fppfTopology)
        (φ : StackInGroupoids.Hom G Y)
        (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
          Q.prop T ((φ.app T).toFunctor.obj w)),
        Pseudofunctor.StrongTrans.vcomp (IntegralSubstack.fullSubstackLift Q hStack φ h) Q.ι = φ := by
      intro G Y Q _ hStack φ h
      cases φ with | mk app nat nn ni nc =>
      simp only [IntegralSubstack.fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
        Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax,
        Oplax.OplaxTrans.vcomp, Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
      congr 1
      funext a b f
      apply Iso.ext
      ext x
      simp
      change (nat f).hom.toNatTrans.app x ≫ 𝟙 _ = (nat f).hom.toNatTrans.app x
      exact Category.comp_id _
    exact hgen (H.openComplementObjects P.X) (H.openComplement_isStack P.X) j.left hfact
  -- Helper 9: Representable open immersion is fiberwise faithful and full.
  have openImm_ff : ∀ {X₀ U₀ : StackInGroupoids.{u}}
      (f : StackInGroupoids.Hom U₀ X₀)
      (openImmersion : representableOpenImmersion X₀.toSchPseudofunctor U₀.toSchPseudofunctor f)
      (b : Scheme.{u}ᵒᵖ),
      (f.app ⟨b⟩).toFunctor.Faithful ∧ (f.app ⟨b⟩).toFunctor.Full := by
    intro X₀ U₀ f openImmersion b
    refine ⟨⟨fun {u₁ u₂} φ₁ φ₂ h => ?_⟩, ⟨fun {u₁ u₂} α => ?_⟩⟩
    · let t₂ := pointTrans X₀.toSchPseudofunctor b.unop ((f.app ⟨b⟩).toFunctor.obj u₂)
      obtain ⟨R, _, _, _⟩ := openImmersion.2.2 b.unop t₂
      let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj b.unop)).obj ⟨b⟩ :=
        ULift.up (Discrete.mk (𝟙 b.unop))
      let η₂ : (f.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
        (Cat.Hom.toNatIso (X₀.toSchPseudofunctor.mapId ⟨b⟩)).symm.app ((f.app ⟨b⟩).toFunctor.obj u₂)
      exact R.map_injective_of_groupoid U₀.isGroupoid ⟨u₂, idB, η₂⟩ φ₁ φ₂ h
    · have : IsGroupoid (X₀.toSchPseudofunctor.obj ⟨b⟩) := X₀.isGroupoid b.unop
      have : IsIso α := IsGroupoid.all_isIso α
      let t₂ := pointTrans X₀.toSchPseudofunctor b.unop ((f.app ⟨b⟩).toFunctor.obj u₂)
      obtain ⟨R, U₁, eU, hOpen⟩ := openImmersion.2.2 b.unop t₂
      let g : U₁ ⟶ b.unop := yoneda.preimage (eU.inv ≫ R.toBase)
      have : IsOpenImmersion g := hOpen
      have hg_eq : yoneda.map g = eU.inv ≫ R.toBase := yoneda.map_preimage _
      have hR_base_inj : ∀ x y : R.space.obj b, R.toBase.app b x = R.toBase.app b y → x = y := by
        intro x y hxy
        have heq : eU.hom ≫ yoneda.map g = R.toBase := by rw [hg_eq, Iso.hom_inv_id_assoc]
        have hx : (eU.hom.app b x : b.unop ⟶ U₁) ≫ g = R.toBase.app b x :=
          ConcreteCategory.congr_hom (NatTrans.congr_app heq b) x
        have hy : (eU.hom.app b y : b.unop ⟶ U₁) ≫ g = R.toBase.app b y :=
          ConcreteCategory.congr_hom (NatTrans.congr_app heq b) y
        have h_eq : (eU.hom.app b x : b.unop ⟶ U₁) = (eU.hom.app b y : b.unop ⟶ U₁) :=
          (cancel_mono g).1 (hx.trans (hxy.trans hy.symm))
        have h2 := congrArg (eU.inv.app b) h_eq
        have hix : eU.inv.app b (eU.hom.app b x) = x :=
          ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) x
        have hiy : eU.inv.app b (eU.hom.app b y) = y :=
          ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) y
        exact hix.symm.trans (h2.trans hiy)
      let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj b.unop)).obj ⟨b⟩ :=
        ULift.up (Discrete.mk (𝟙 b.unop))
      let η₂ : (f.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
        (Cat.Hom.toNatIso (X₀.toSchPseudofunctor.mapId ⟨b⟩)).symm.app ((f.app ⟨b⟩).toFunctor.obj u₂)
      let c₁ : CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
        ⟨u₁, idB, asIso α ≪≫ η₂⟩
      let c₂ : CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
        ⟨u₂, idB, η₂⟩
      have hbase : ∀ c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor,
          R.toBase.app b (R.pointOf c) = pt (yoneda.obj b.unop) c.snd := by
        intro c
        obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).1 (R.pointOf_objOf _)
        exact hom_eq (yoneda.obj b.unop) e.hom.snd
      have hpt : R.pointOf c₁ = R.pointOf c₂ :=
        hR_base_inj _ _ ((hbase c₁).trans (hbase c₂).symm)
      obtain ⟨e⟩ := (R.pointOf_eq_iff).1 hpt
      refine ⟨e.hom.fst, ?_⟩
      have hsnd : e.hom.snd = 𝟙 idB := Discrete.hom_eq
      have hw := e.hom.w
      have hmap_id : (t₂.app ⟨b⟩).toFunctor.map e.hom.snd = 𝟙 ((t₂.app ⟨b⟩).toFunctor.obj idB) := by
        rw [hsnd]; exact (t₂.app ⟨b⟩).toFunctor.map_id idB
      have hw' : (f.app ⟨b⟩).toFunctor.map e.hom.fst ≫ c₂.iso.hom = c₁.iso.hom := by
        rw [hw, hmap_id, Category.comp_id]
      have hc1 : c₁.iso.hom = α ≫ η₂.hom := rfl
      have hc2 : c₂.iso.hom = η₂.hom := rfl
      rw [hc1, hc2] at hw'
      calc (f.app ⟨b⟩).toFunctor.map e.hom.fst
          = (f.app ⟨b⟩).toFunctor.map e.hom.fst ≫ (η₂.hom ≫ η₂.inv) := by
            rw [η₂.hom_inv_id, Category.comp_id]
        _ = ((f.app ⟨b⟩).toFunctor.map e.hom.fst ≫ η₂.hom) ≫ η₂.inv :=
            (Category.assoc _ _ _).symm
        _ = (α ≫ η₂.hom) ≫ η₂.inv := congrArg (· ≫ η₂.inv) hw'
        _ = α ≫ (η₂.hom ≫ η₂.inv) := Category.assoc _ _ _
        _ = α := by rw [η₂.hom_inv_id, Category.comp_id]
  -- Helper 10: Construct the StackOver.Hom and prove it is fiberwise an equivalence.
  have htoBase : Pseudofunctor.StrongTrans.vcomp eV_left (H.openComplement P).1.toBase = V.toBase := by
    have hassoc : ∀ {A B C : SchPseudofunctor.{u}}
        (f : A.StrongTrans B) (g : B.StrongTrans C)
        (h : C.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Spec (CommRingCat.of K))))),
        Pseudofunctor.StrongTrans.vcomp f (Pseudofunctor.StrongTrans.vcomp g h) =
        Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp f g) h := by
      intro A B C f g h
      cases f; cases g; cases h
      simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
        Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
      congr 1
      funext a b k
      apply Iso.ext
      ext x
      exact Discrete.hom_eq
    refine (hassoc eV_left (H.openComplementObjects P.X).ι P.toBase).trans ?_
    change Pseudofunctor.StrongTrans.vcomp (eV_left ≫ ι) P.toBase = V.toBase
    rw [hcomp_eq]
    exact j.w
  refine ⟨CategoryTheory.Over.homMk eV_left htoBase, ?_, hcomp_eq⟩
  rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T_sch
  let T : LocallyDiscrete Scheme.{u}ᵒᵖ := .mk (op T_sch)
  have : (gmap.left.app T).toFunctor.IsEquivalence :=
    projectiveCompletionGraphMap_isEquiv X hX.1 E hE bundle T_sch
  have : (incl.left.app T).toFunctor.Faithful :=
    (openImm_ff incl.left (projectiveCompletionAffineChartIncl_isOpen X hX.1 E hE) T.as).1
  have : (incl.left.app T).toFunctor.Full :=
    (openImm_ff incl.left (projectiveCompletionAffineChartIncl_isOpen X hX.1 E hE) T.as).2
  have : (j.left.app T).toFunctor.Faithful := inferInstanceAs
    ((gmap.left.app T).toFunctor ⋙ (incl.left.app T).toFunctor).Faithful
  have : (j.left.app T).toFunctor.Full := inferInstanceAs
    ((gmap.left.app T).toFunctor ⋙ (incl.left.app T).toFunctor).Full
  have : (eV_left.app T).toFunctor.Faithful := by
    constructor
    intro a b f g h
    exact (j.left.app T).toFunctor.map_injective (congrArg (fun k => (ι.app T).toFunctor.map k) h)
  have : (eV_left.app T).toFunctor.Full := by
    constructor
    intro a b f
    exact ⟨(j.left.app T).toFunctor.preimage f.hom, by
      apply ObjectProperty.hom_ext
      exact (j.left.app T).toFunctor.map_preimage f.hom⟩
  have : (eV_left.app T).toFunctor.EssSurj := by
    constructor
    intro y
    have hy : (H.openComplementObjects P.X).prop T y.obj := y.property
    have hin : projectiveCompletionInAffineChart X hX.1 E hE ⟨T_sch, y.obj.base⟩ y.obj.fiber.down.as :=
      (mem_openComplement_iff ⟨T_sch, y.obj.base⟩ y.obj.fiber.down.as).1 hy
    let c : U_chart.X.toSchPseudofunctor.obj T :=
      ⟨y.obj.base, ULift.up (Discrete.mk ⟨y.obj.fiber.down.as, hin⟩)⟩
    let w : V.X.toSchPseudofunctor.obj T := (gmap.left.app T).toFunctor.objPreimage c
    let α : (gmap.left.app T).toFunctor.obj w ≅ c := (gmap.left.app T).toFunctor.objObjPreimageIso c
    refine ⟨w, ⟨ObjectProperty.isoMk ((H.openComplementObjects P.X).prop T)
      ((incl.left.app T).toFunctor.mapIso α)⟩⟩
  exact Functor.IsEquivalence.mk ‹_› ‹_› ‹_›

end HodgeAtoms.Stack
