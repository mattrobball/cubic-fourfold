module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import Mathlib.AlgebraicGeometry.ResidueField

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Representing-scheme step of the local lift, deduced from its geometric case:
given the pairwise coarse scheme `M i j` as in
`relation_chart_point_local_lift_of_geometric`, representability of `f j` by étale
algebraic spaces applied to the map `T ⟶ X` given by `zᵢ` gives a scheme `Z0` étale
over `T` carrying an object of `W j` over the pullback of `f i zᵢ`, together with the
map `σ : Z0 ⟶ M i j` induced by `c` on the pair consisting of the pullback of `zᵢ` and
this object; `σ` lies over the coarse point of the pullback of `zᵢ` and over the
coarse point of the object, by the triangle compatibilities for `c`. Moreover every
geometric point of `T` lifts, after a field extension, to a point of `Z0` at which
`σ` agrees with `r` over `T`: the geometric hypothesis gives the object over the
extension, it corresponds to a point of the representing space, an étale presentation
lifts that point to `Z0`, and the two maps into `M i j` agree after both `mi` and
`mj` (the latter by the geometric coarse-point computation), hence agree since
`(mi, mj)` is jointly monic. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_point_local_lift_of_geometric_rep"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPoint_localLift_ofGeometric_rep (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (hW : ∀ i, IsAlgebraicStack (W i))
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (W i)),
      ∃ (R : SpaceRep (v i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i))
    (hf_stab : ∀ i, IsStabilizerPreserving (f i))
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : I → I → Scheme.{u}) (mi : ∀ i j, M i j ⟶ U i) (mj : ∀ i j, M i j ⟶ U j)
    (c : ∀ i j, Pseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (hEt : ∀ i j, Etale (mi i j) ∧ Etale (mj i j))
    (hInit : ∀ i j (A : AlgSpace.{u})
      (ψ : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! φ : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c i j).vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) ψ))
    (hTriI : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))
    (hTriJ : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c i j).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))))
    (hGeo : ∀ (i j : I) (T : Scheme.{u})
      (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j) (r : T ⟶ M i j),
      r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) →
      r ≫ mj i j = uⱼ →
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ T),
        ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
          letI := instFL
          letI := instAlgL
          ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
            (zⱼ : (W j).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩),
            Nonempty (((f j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj zⱼ ≅
              (X.toSchPseudofunctor.map (ι ≫ t).op.toLoc).toFunctor.obj
                (((f i).app ⟨op T⟩).toFunctor.obj zᵢ)) ∧
            pt (yoneda.obj (U j))
                (((w j).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj zⱼ) =
              (ι ≫ t) ≫ uⱼ) :
    ∀ (i j : I) (T : Scheme.{u})
      (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j) (r : T ⟶ M i j),
      r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) →
      r ≫ mj i j = uⱼ →
      ∃ (Z0 : Scheme.{u}) (p0 : Z0 ⟶ T) (σ : Z0 ⟶ M i j)
        (zⱼ0 : (W j).toSchPseudofunctor.obj ⟨op Z0⟩),
        Etale p0 ∧
        Nonempty (((f j).app ⟨op Z0⟩).toFunctor.obj zⱼ0 ≅
          (X.toSchPseudofunctor.map p0.op.toLoc).toFunctor.obj
            (((f i).app ⟨op T⟩).toFunctor.obj zᵢ)) ∧
        σ ≫ mi i j =
          p0 ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
        σ ≫ mj i j =
          pt (yoneda.obj (U j)) (((w j).app ⟨op Z0⟩).toFunctor.obj zⱼ0) ∧
        ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ T),
          ∃ (L : Type u) (instFL : Field L),
            letI := instFL
            ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
              (φ : Spec (CommRingCat.of L) ⟶ Z0),
              φ ≫ p0 = ι ≫ t ∧ φ ≫ σ = (ι ≫ t) ≫ r := by
  intro i j T zᵢ uⱼ r hri hrj
  classical
  let tX : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    pointTrans X.toSchPseudofunctor T (((f i).app ⟨op T⟩).toFunctor.obj zᵢ)
  obtain ⟨R, hR⟩ := (hf_et j).2.2 T tX
  obtain ⟨π, hπ⟩ := hR
  set p0 : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase) with hp0_def
  set y0 : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U) with hy0_def
  set c0 := R.objOf y0 with hc0_def
  have hbase : R.toBase.app (op π.U) y0 = p0 := by
    show ((π.a ≫ R.toBase).app (op π.U) (𝟙 π.U)) = _
    have hpre : yoneda.preimage ((π.a ≫ R.toBase)) =
        yonedaEquiv ((π.a ≫ R.toBase)) := by
      rw [← yonedaEquiv_yoneda_map (yoneda.preimage ((π.a ≫ R.toBase))),
        Functor.map_preimage]
    rw [hp0_def, hpre, yonedaEquiv_apply]
  have hsnd : c0.snd = ULift.up (Discrete.mk p0) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U)).injective
    show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U) c0.snd = _
    rw [← R.toBase_app]
    exact hbase
  have hobj : (tX.app ⟨op π.U⟩).toFunctor.obj c0.snd =
      (X.toSchPseudofunctor.map p0.op.toLoc).toFunctor.obj
        (((f i).app ⟨op T⟩).toFunctor.obj zᵢ) := by
    rw [hsnd]
    rfl
  set e0 : ((f j).app ⟨op π.U⟩).toFunctor.obj c0.fst ≅
      (X.toSchPseudofunctor.map p0.op.toLoc).toFunctor.obj
        (((f i).app ⟨op T⟩).toFunctor.obj zᵢ) := c0.iso ≪≫ eqToIso hobj with he0_def
  set pair0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op π.U⟩ :=
    ⟨((W i).toSchPseudofunctor.map p0.op.toLoc).toFunctor.obj zᵢ, c0.fst,
      (Cat.Hom.toNatIso ((f i).naturality p0.op.toLoc)).app zᵢ ≪≫ e0.symm⟩ with hpair_def
  set σ : π.U ⟶ M i j :=
    pt (yoneda.obj (M i j)) (((c i j).app ⟨op π.U⟩).toFunctor.obj pair0) with hσ_def
  have hptI : ∀ (S : Scheme.{u})
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
      pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y) ≫ mi i j := by
    intro S y
    obtain ⟨μ⟩ := hTriI i j
    have hpt : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (U i))
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp
              (w i)).app ⟨op S⟩).toFunctor.obj y) :=
      hom_eq (yoneda.obj (U i)) ((μ.app ⟨op S⟩).toNatTrans.app y)
    have hleft : pt (yoneda.obj (U i))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom)).app
            ⟨op S⟩).toFunctor.obj y) =
        (AlgSpace.ofScheme.map (mi i j)).hom.app (op S)
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y)) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (AlgSpace.ofScheme.map (mi i j)).hom (((c i j).app ⟨op S⟩).toFunctor.obj y)
    rw [AlgSpace.ofScheme_map_hom] at hleft
    exact hpt.symm.trans hleft
  have hptJ : ∀ (S : Scheme.{u})
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op S⟩),
      pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y) ≫ mj i j := by
    intro S y
    obtain ⟨μ⟩ := hTriJ i j
    have hpt : pt (yoneda.obj (U j))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom)).app
            ⟨op S⟩).toFunctor.obj y) =
        pt (yoneda.obj (U j))
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp
              (w j)).app ⟨op S⟩).toFunctor.obj y) :=
      hom_eq (yoneda.obj (U j)) ((μ.app ⟨op S⟩).toNatTrans.app y)
    have hleft : pt (yoneda.obj (U j))
        ((((c i j).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom)).app
            ⟨op S⟩).toFunctor.obj y) =
        (AlgSpace.ofScheme.map (mj i j)).hom.app (op S)
          (pt (yoneda.obj (M i j)) (((c i j).app ⟨op S⟩).toFunctor.obj y)) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (AlgSpace.ofScheme.map (mj i j)).hom (((c i j).app ⟨op S⟩).toFunctor.obj y)
    rw [AlgSpace.ofScheme_map_hom] at hleft
    exact hpt.symm.trans hleft
  have hσi_eq : σ ≫ mi i j =
      p0 ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) := by
    have h2 : pt (yoneda.obj (U i))
        (((w i).app ⟨op π.U⟩).toFunctor.obj
          (((W i).toSchPseudofunctor.map p0.op.toLoc).toFunctor.obj zᵢ)) =
        p0 ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) :=
      hom_eq (yoneda.obj (U i)) (((w i).naturality p0.op.toLoc).hom.toNatTrans.app zᵢ)
    exact (hptI π.U pair0).symm.trans h2
  have hσj_eq : σ ≫ mj i j =
      pt (yoneda.obj (U j)) (((w j).app ⟨op π.U⟩).toFunctor.obj c0.fst) :=
    (hptJ π.U pair0).symm
  refine ⟨π.U, p0, σ, c0.fst, hπ, ⟨e0⟩, hσi_eq, hσj_eq, ?_⟩
  · intro K _instK _instAlgK t
    obtain ⟨L0, instFL0, instAlgL0, ι0, zⱼL, ⟨eL⟩, hcoarseL⟩ :=
      hGeo i j T zᵢ uⱼ r hri hrj K t
    letI := instFL0
    letI := instAlgL0
    set cL : CategoricalPullback ((f j).app ⟨op (Spec (CommRingCat.of L0))⟩).toFunctor
        (tX.app ⟨op (Spec (CommRingCat.of L0))⟩).toFunctor :=
      ⟨zⱼL, ULift.up (Discrete.mk (ι0 ≫ t)), eL⟩ with hcL_def
    set yL : R.space.obj (op (Spec (CommRingCat.of L0))) := R.pointOf cL with hyL_def
    have hsndL : (R.objOf yL).snd = ULift.up (Discrete.mk (ι0 ≫ t)) := by
      have e2 : Nonempty (cL ≅ R.objOf yL) :=
        R.pointOf_eq_iff.mp (by rw [R.pointOf_objOf])
      obtain ⟨e2⟩ := e2
      have h := (Limits.CategoricalPullback.π₂ _ _).mapIso e2
      apply ULift.ext
      apply Discrete.ext
      exact Discrete.eq_of_hom h.inv
    have hbaseL : R.toBase.app (op (Spec (CommRingCat.of L0))) yL = ι0 ≫ t := by
      rw [SpaceRep.toBase_app, hsndL]
      rfl
    let hr := π.isEtaleAtlas.relativelyRepresentable
    let W' := hr.pullback (yonedaEquiv.symm yL)
    let fst' : W' ⟶ π.U := hr.fst' _
    let sndm : W' ⟶ Spec (CommRingCat.of L0) := hr.snd _
    have hPB : CategoryTheory.IsPullback (yoneda.map fst') (yoneda.map sndm) (π.a)
        (yonedaEquiv.symm yL) := hr.isPullback' _
    have hs : Surjective sndm := π.isEtaleAtlas.surjective_snd _
    obtain ⟨pt0⟩ : Nonempty ↥(Spec (CommRingCat.of L0)) := inferInstance
    obtain ⟨w0, _hw0⟩ := @Scheme.Hom.surjective _ _ sndm hs pt0
    set ψκ : Spec (W'.residueField w0) ⟶ W' := W'.fromSpecResidueField w0 with hψκ_def
    set φ : Spec (W'.residueField w0) ⟶ π.U := ψκ ≫ fst' with hφ_def
    set ψL : Spec (W'.residueField w0) ⟶ Spec (CommRingCat.of L0) := ψκ ≫ sndm with hψL_def
    have hmap : fst' ≫ p0 = sndm ≫ (ι0 ≫ t) := by
      have key : yoneda.map (fst' ≫ p0) = yoneda.map (sndm ≫ (ι0 ≫ t)) := by
        rw [hp0_def, Functor.map_comp, Functor.map_preimage yoneda (π.a ≫ R.toBase),
          Functor.map_comp, ← Category.assoc, hPB.w, Category.assoc]
        congr 1
        have h2 : yonedaEquiv (yonedaEquiv.symm yL ≫ R.toBase) =
            yonedaEquiv (yoneda.map (ι0 ≫ t)) := by
          rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply, hbaseL]
        exact yonedaEquiv.injective h2
      have h3 := congrArg yonedaEquiv key
      rwa [yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at h3
    have hφp : φ ≫ p0 = (ψL ≫ ι0) ≫ t := by
      rw [hφ_def, Category.assoc, hmap]
      simp only [hψL_def, Category.assoc]
    have hmorph : yoneda.map φ ≫ π.a = yoneda.map ψL ≫ yonedaEquiv.symm yL := by
      calc yoneda.map φ ≫ π.a = yoneda.map ψκ ≫ (yoneda.map fst' ≫ π.a) := by
            rw [hφ_def, Functor.map_comp, ← Category.assoc]
        _ = yoneda.map ψκ ≫ (yoneda.map sndm ≫ yonedaEquiv.symm yL) := by rw [hPB.w]
        _ = yoneda.map ψL ≫ yonedaEquiv.symm yL := by
            rw [hψL_def, Functor.map_comp, Category.assoc]
    have hyκ : π.a.app (op (Spec (W'.residueField w0))) φ = R.space.map ψL.op yL := by
      have h2 := congrArg
        (fun F : yoneda.obj (Spec (W'.residueField w0)) ⟶ R.space =>
          F.app (op (Spec (W'.residueField w0)))) hmorph
      have h3 := ConcreteCategory.congr_hom h2 (𝟙 (Spec (W'.residueField w0)))
      simpa using h3
    have hy0φ : R.space.map φ.op y0 = π.a.app (op (Spec (W'.residueField w0))) φ := by
      have h3 := ConcreteCategory.congr_hom (π.a.naturality φ.op) (𝟙 π.U)
      simpa [hy0_def] using h3.symm
    have hpointφ : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f j) tX
        φ.op).obj c0) = R.space.map ψL.op yL := by
      rw [R.pointOf_restrict, hc0_def, R.pointOf_objOf, hy0φ, hyκ]
    have hpointψ : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f j) tX
        ψL.op).obj cL) = R.space.map ψL.op yL := by
      rw [R.pointOf_restrict, ← hyL_def]
    obtain ⟨eκ⟩ := R.pointOf_eq_iff.mp (hpointφ.trans hpointψ.symm)
    have efst : ((W j).toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj c0.fst ≅
        ((W j).toSchPseudofunctor.map ψL.op.toLoc).toFunctor.obj zⱼL :=
      (Limits.CategoricalPullback.π₁ _ _).mapIso eκ
    have hptφ : φ ≫ pt (yoneda.obj (U j))
        (((w j).app ⟨op π.U⟩).toFunctor.obj c0.fst) =
        (ψL ≫ ι0) ≫ t ≫ uⱼ := by
      have step1 : pt (yoneda.obj (U j))
          (((w j).app ⟨op (Spec (W'.residueField w0))⟩).toFunctor.obj
            (((W j).toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj c0.fst)) =
          φ ≫ pt (yoneda.obj (U j)) (((w j).app ⟨op π.U⟩).toFunctor.obj c0.fst) :=
        hom_eq (yoneda.obj (U j)) (((w j).naturality φ.op.toLoc).hom.toNatTrans.app c0.fst)
      have step2 : pt (yoneda.obj (U j))
          (((w j).app ⟨op (Spec (W'.residueField w0))⟩).toFunctor.obj
            (((W j).toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj c0.fst)) =
          pt (yoneda.obj (U j))
            (((w j).app ⟨op (Spec (W'.residueField w0))⟩).toFunctor.obj
              (((W j).toSchPseudofunctor.map ψL.op.toLoc).toFunctor.obj zⱼL)) :=
        hom_eq (yoneda.obj (U j))
          (((w j).app ⟨op (Spec (W'.residueField w0))⟩).toFunctor.map efst.hom)
      have step3 : pt (yoneda.obj (U j))
          (((w j).app ⟨op (Spec (W'.residueField w0))⟩).toFunctor.obj
            (((W j).toSchPseudofunctor.map ψL.op.toLoc).toFunctor.obj zⱼL)) =
          ψL ≫ pt (yoneda.obj (U j))
            (((w j).app ⟨op (Spec (CommRingCat.of L0))⟩).toFunctor.obj zⱼL) :=
        hom_eq (yoneda.obj (U j)) (((w j).naturality ψL.op.toLoc).hom.toNatTrans.app zⱼL)
      calc φ ≫ pt (yoneda.obj (U j)) (((w j).app ⟨op π.U⟩).toFunctor.obj c0.fst)
          = ψL ≫ pt (yoneda.obj (U j))
              (((w j).app ⟨op (Spec (CommRingCat.of L0))⟩).toFunctor.obj zⱼL) := by
            rw [← step1, step2, step3]
        _ = ψL ≫ ((ι0 ≫ t) ≫ uⱼ) := congrArg (ψL ≫ ·) hcoarseL
        _ = (ψL ≫ ι0) ≫ t ≫ uⱼ := by simp only [Category.assoc]
    refine ⟨↥(W'.residueField w0), inferInstance, ψL ≫ ι0, φ, hφp, ?_⟩
    have hmono := glue_wellNighAffine_coarseSpaces_relationChartJointlyMono X hX W hW V hV v hv
      f hf_et hf_sep hf_stab U hU w hw_init M mi mj c hEt hInit hTriI hTriJ i j
    haveI := hmono
    apply JointlyMono₂.right_cancellation (p₁ := mi i j) (p₂ := mj i j)
    · calc (φ ≫ σ) ≫ mi i j = φ ≫ (σ ≫ mi i j) := Category.assoc _ _ _
        _ = φ ≫ p0 ≫
            pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) := by rw [hσi_eq]
        _ = ((ψL ≫ ι0) ≫ t) ≫
            pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) := by
          rw [← Category.assoc, hφp]
        _ = (((ψL ≫ ι0) ≫ t) ≫ r) ≫ mi i j := by
          rw [← hri]
          simp only [Category.assoc]
    · calc (φ ≫ σ) ≫ mj i j = φ ≫ (σ ≫ mj i j) := Category.assoc _ _ _
        _ = φ ≫ pt (yoneda.obj (U j)) (((w j).app ⟨op π.U⟩).toFunctor.obj c0.fst) := by
          rw [hσj_eq]
        _ = ((ψL ≫ ι0) ≫ t) ≫ uⱼ := by
          rw [hptφ]
          simp only [Category.assoc]
        _ = (((ψL ≫ ι0) ≫ t) ≫ r) ≫ mj i j := by
          rw [← hrj]
          simp only [Category.assoc]

end HodgeAtoms.Stack
