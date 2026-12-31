module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.stacks_086U_decent_dense_open_scheme
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Pure reduction: if `ψ` has dense point range, then the lower map in the coarse-open
square is dominant. The composite `V_B → V → M → M₂` has dense point range, it equals
`V_B → B → M₂` by the square, and `j_B` is an open embedding on points, so `f` sends the
generic point of `V_B` to the generic point of `B`. -/
private theorem coarseGenericFibreDominance_of_denseRange_psi {P Q : SchemePresheaf.{u}}
    {B V V_B : Scheme.{u}} [IsIntegral B] [IsIntegral V] [IsIntegral V_B]
    (jB : yoneda.obj B ⟶ Q) (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (jV : yoneda.obj V ⟶ P) (hjV_open : (@IsOpenImmersion).presheaf jV)
    (hjV_dense : DenseRange (Points.map jV))
    (ψ : P ⟶ Q) (hψdense : DenseRange (Points.map ψ))
    (i : V_B ⟶ V) (hi : IsOpenImmersion i) (f : V_B ⟶ B)
    (hsq : yoneda.map i ≫ jV ≫ ψ = yoneda.map f ≫ jB) :
    IsDominant f := by
  classical
  have hschemePoint_surj : ∀ (T : Scheme.{u}), Function.Surjective (schemePoint T) := by
    intro T p
    obtain ⟨ξ, rfl⟩ := Points.exists_rep p
    obtain ⟨-, hne⟩ := isSpecOfField_subsingleton ξ.isSpecOfField
    let s : ξ.S := Classical.choice hne
    let m : ξ.S ⟶ T := yoneda.preimage (yonedaEquiv.symm ξ.x)
    refine ⟨m s, ?_⟩
    rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (ξ.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      ξ.S.fromSpecResidueField s, ?_⟩
    simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
  have heB : Topology.IsOpenEmbedding
      (fun b : B => Points.map jB (schemePoint B b)) :=
    isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion jB hjB_open
  have heV : Topology.IsOpenEmbedding
      (fun v : V => Points.map jV (schemePoint V v)) :=
    isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion jV hjV_open
  have heV_dense : DenseRange (fun v : V => Points.map jV (schemePoint V v)) := by
    have hrange : Set.range (fun v : V => Points.map jV (schemePoint V v)) =
        Set.range (Points.map jV) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨schemePoint V v, rfl⟩
      · rintro ⟨p, rfl⟩
        obtain ⟨v, hv⟩ := hschemePoint_surj V p
        exact ⟨v, by simp [hv]⟩
    rw [denseRange_iff_closure_range] at hjV_dense ⊢
    rw [hrange]
    exact hjV_dense
  have hi_dense : DenseRange (⇑i) := by
    haveI : IsOpenImmersion i := hi
    have hopen : IsOpen (Set.range (⇑i : V_B → V)) := by
      have h := (Scheme.Hom.isOpenEmbedding i).isOpenMap Set.univ isOpen_univ
      simpa using h
    have hne : (Set.range (⇑i : V_B → V)).Nonempty :=
      ⟨i (genericPoint V_B), genericPoint V_B, rfl⟩
    exact hopen.dense hne
  have hcomp_dense : DenseRange (Points.map ψ ∘
      ((fun v : V => Points.map jV (schemePoint V v)) ∘ ⇑i)) :=
    hψdense.comp (heV_dense.comp hi_dense heV.continuous) (pointsMap_continuous ψ)
  have hF_eq : ∀ x : V_B, Points.map jB (schemePoint B (f x)) =
      Points.map ψ (Points.map jV (schemePoint V (i x))) := by
    intro x
    calc Points.map jB (schemePoint B (f x))
        = Points.map jB (Points.map (yoneda.map f) (schemePoint V_B x)) := by
          rw [schemePoint_map]
      _ = Points.map (yoneda.map f ≫ jB) (schemePoint V_B x) := by
          rw [pointsMap_comp]
      _ = Points.map (yoneda.map i ≫ jV ≫ ψ) (schemePoint V_B x) := by
          rw [hsq]
      _ = Points.map ψ (Points.map jV (Points.map (yoneda.map i) (schemePoint V_B x))) := by
          simp only [pointsMap_comp]
      _ = Points.map ψ (Points.map jV (schemePoint V (i x))) := by
          rw [schemePoint_map]
  have hF_dense : DenseRange (fun x : V_B => Points.map jB (schemePoint B (f x))) := by
    have hfun : (fun x : V_B => Points.map jB (schemePoint B (f x))) =
        Points.map ψ ∘ ((fun v : V => Points.map jV (schemePoint V v)) ∘ ⇑i) :=
      funext fun x => hF_eq x
    rw [hfun]
    exact hcomp_dense
  have hcontF : Continuous (fun x : V_B => Points.map jB (schemePoint B (f x))) :=
    heB.continuous.comp (Scheme.Hom.continuous f)
  have hFgen_closure : closure ({Points.map jB (schemePoint B (f (genericPoint V_B)))} :
      Set (Points Q)) = Set.univ := by
    have hd : Dense ({genericPoint V_B} : Set V_B) := by
      rw [dense_iff_closure_eq]
      exact genericPoint_closure _
    have hsub : Set.range (fun x : V_B => Points.map jB (schemePoint B (f x))) ⊆
        closure ({Points.map jB (schemePoint B (f (genericPoint V_B)))} : Set (Points Q)) := by
      have h := hcontF.range_subset_closure_image_dense
        (s := ({genericPoint V_B} : Set V_B)) hd
      rwa [Set.image_singleton] at h
    have hle : closure (Set.range
        (fun x : V_B => Points.map jB (schemePoint B (f x)))) ⊆
        closure ({Points.map jB (schemePoint B (f (genericPoint V_B)))} : Set (Points Q)) :=
      closure_minimal hsub isClosed_closure
    rw [hF_dense.closure_range] at hle
    exact Set.eq_univ_of_univ_subset hle
  have hBgen_closure : closure ({Points.map jB (schemePoint B (genericPoint B))} :
      Set (Points Q)) = Set.univ := by
    have hd : Dense ({genericPoint B} : Set B) := by
      rw [dense_iff_closure_eq]
      exact genericPoint_closure _
    have hsub : Set.range (fun b : B => Points.map jB (schemePoint B b)) ⊆
        closure ({Points.map jB (schemePoint B (genericPoint B))} : Set (Points Q)) := by
      have h := heB.continuous.range_subset_closure_image_dense
        (s := ({genericPoint B} : Set B)) hd
      rwa [Set.image_singleton] at h
    have hrange : Set.range (fun b : B => Points.map jB (schemePoint B b)) =
        Set.range (Points.map jB) := by
      ext y
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨schemePoint B b, rfl⟩
      · rintro ⟨p, rfl⟩
        obtain ⟨b, hb⟩ := hschemePoint_surj B p
        exact ⟨b, by simp [hb]⟩
    apply Set.eq_univ_of_univ_subset
    rw [← hjB_dense.closure_range, ← hrange]
    exact closure_minimal hsub isClosed_closure
  have hFgen : IsGenericPoint (Points.map jB (schemePoint B (f (genericPoint V_B))))
      Set.univ :=
    isGenericPoint_def.mpr hFgen_closure
  have hBgen : IsGenericPoint (Points.map jB (schemePoint B (genericPoint B))) Set.univ :=
    isGenericPoint_def.mpr hBgen_closure
  have hspec1 : Points.map jB (schemePoint B (f (genericPoint V_B))) ⤳
      Points.map jB (schemePoint B (genericPoint B)) :=
    hFgen.specializes_iff_mem.mpr (Set.mem_univ _)
  have hspec2 : Points.map jB (schemePoint B (genericPoint B)) ⤳
      Points.map jB (schemePoint B (f (genericPoint V_B))) :=
    hBgen.specializes_iff_mem.mpr (Set.mem_univ _)
  have hab : f (genericPoint V_B) ⤳ genericPoint B :=
    heB.isInducing.specializes_iff.mp hspec1
  have hba : genericPoint B ⤳ f (genericPoint V_B) :=
    heB.isInducing.specializes_iff.mp hspec2
  have heq : f (genericPoint V_B) = genericPoint B :=
    T0Space.t0 (hab.antisymm hba)
  exact isDominant_iff_genericPoint_eq.mpr heq

/-- The coarse factor `ψ` has dense point range: the generic point of `B`, mapped into `M₂`,
lies in its range, via a point of the represented generic fibre `F`, lifted from the
normalization source to its whole closed substack and mapped through the coarse space. -/
private theorem coarseGenericFibreDominance_denseRange_psi {K : Type u} [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj) [IsIntegral B]
    (hjB_dense : DenseRange (Points.map jB))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π_W : StackOver.Hom (νM₁.sourceWhole.W.toStackOver νM₁.source) (StackOver.ofAlgSpace M))
    (ψ : M.left.obj ⟶ M₂.left.obj)
    (hψmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π_W.left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ))
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp
          (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left)
        gStack.left))) :
    DenseRange (Points.map ψ) := by
  classical
  have hschemePoint_surj : ∀ (T : Scheme.{u}), Function.Surjective (schemePoint T) := by
    intro T p
    obtain ⟨ξ, rfl⟩ := Points.exists_rep p
    obtain ⟨-, hne⟩ := isSpecOfField_subsingleton ξ.isSpecOfField
    let s : ξ.S := Classical.choice hne
    let m : ξ.S ⟶ T := yoneda.preimage (yonedaEquiv.symm ξ.x)
    refine ⟨m s, ?_⟩
    rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (ξ.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      ξ.S.fromSpecResidueField s, ?_⟩
    simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
  have hgenB : closure {Points.map jB (schemePoint B (genericPoint B))} = Set.univ := by
    have hcontB : Continuous (fun v : B => Points.map jB (schemePoint B v)) :=
      continuous_iSup_rng (i := B)
        (continuous_iSup_rng (i := jB) continuous_coinduced_rng)
    have hd : Dense ({genericPoint B} : Set B) := by
      rw [dense_iff_closure_eq]
      exact @genericPoint_closure ↥B _ _ _
    have hsub : Set.range (fun v : B => Points.map jB (schemePoint B v)) ⊆
        closure {Points.map jB (schemePoint B (genericPoint B))} := by
      have h := hcontB.range_subset_closure_image_dense
        (s := ({genericPoint B} : Set B)) hd
      rwa [Set.image_singleton] at h
    have hrange : Set.range (fun v : B => Points.map jB (schemePoint B v)) =
        Set.range (Points.map jB) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨schemePoint B v, rfl⟩
      · rintro ⟨p, rfl⟩
        obtain ⟨v, hv⟩ := hschemePoint_surj B p
        exact ⟨v, by simp [hv]⟩
    apply Set.eq_univ_of_univ_subset
    rw [← hjB_dense.closure_range, ← hrange]
    exact closure_minimal hsub isClosed_closure
  have hmem : Points.map jB (schemePoint B (genericPoint B)) ∈
      Set.range (Points.map ψ) := by
    let bF : Scheme.{u} := Spec (F.residueField (genericPoint F))
    have hFspec : IsSpecOfField bF :=
      IsSpecOfField.ofSpec (F.residueField (genericPoint F)) (Field.toIsField _)
    let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
      show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
    let tB : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
    let xR : R.space.obj (op bF) :=
      e.hom.app (op bF) (F.fromSpecResidueField (genericPoint F))
    let P := R.objOf xR
    let xL : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op bF⟩ :=
      ⟨P.fst, by rw [νM₁.source_is_whole]; trivial⟩
    let aMpt : M.left.obj.obj (op bF) :=
      pt M.left.obj ((π_W.left.app ⟨op bF⟩).toFunctor.obj xL)
    let aM₁pt : M₁.left.obj.obj (op bF) :=
      pt M₁.left.obj ((iν.left.app ⟨op bF⟩).toFunctor.obj P.fst)
    let s : bF ⟶ Spec (B.residueField (genericPoint B)) :=
      pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) P.snd
    have hiso : Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
        (((Pseudofunctor.StrongTrans.vcomp iν.left gStack.left).app ⟨op bF⟩).toFunctor.obj
          P.fst) =
        Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
          ((tB.app ⟨op bF⟩).toFunctor.obj P.snd) :=
      Pseudofunctor.ofPresheaf.eq_of_hom P.iso.hom
    have hg_app : ∀ z : (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor.obj ⟨op bF⟩,
        Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
          ((gStack.left.app ⟨op bF⟩).toFunctor.obj z) =
        g.left.hom.app (op bF) (pt M₁.left.obj z) := by
      intro z
      rw [hg_eq]
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
    have hL : Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
        (((Pseudofunctor.StrongTrans.vcomp iν.left gStack.left).app ⟨op bF⟩).toFunctor.obj
          P.fst) =
        g.left.hom.app (op bF) aM₁pt :=
      hg_app ((iν.left.app ⟨op bF⟩).toFunctor.obj P.fst)
    have ht_app : ∀ w : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.obj
        ⟨op bF⟩,
      Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
        (((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
          ⟨op bF⟩).toFunctor.obj w) =
        M₂.left.obj.map
          (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) w).op
          (jB.app (op (Spec (B.residueField (genericPoint B))))
            (B.fromSpecResidueField (genericPoint B))) := by
      intro w
      have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
          (((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
            ⟨op bF⟩).toFunctor.obj w) =
          ((yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op bF))
            (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) w) :=
        Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
      rw [h1]
      show jB.app (op bF)
          ((pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) w) ≫
            B.fromSpecResidueField (genericPoint B)) = _
      exact jB.naturality_apply _ _
    have hR : Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
        ((tB.app ⟨op bF⟩).toFunctor.obj P.snd) =
        M₂.left.obj.map s.op
          (jB.app (op (Spec (B.residueField (genericPoint B))))
            (B.fromSpecResidueField (genericPoint B))) :=
      ht_app P.snd
    have heq : g.left.hom.app (op bF) aM₁pt =
        M₂.left.obj.map s.op
          (jB.app (op (Spec (B.residueField (genericPoint B))))
            (B.fromSpecResidueField (genericPoint B))) := by
      rw [← hL, ← hR]
      exact hiso
    obtain ⟨mod⟩ := hψmod
    have hmodpt : pt M₂.left.obj
        (((π_W.left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ)).app ⟨op bF⟩).toFunctor.obj xL) =
        pt M₂.left.obj
          (((Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp
              (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left iν.left)
            gStack.left).app ⟨op bF⟩).toFunctor.obj xL) :=
      hom_eq _ ((mod.app ⟨op bF⟩).toNatTrans.app xL)
    have hleft : pt M₂.left.obj
        (((π_W.left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ)).app ⟨op bF⟩).toFunctor.obj xL) =
        ψ.app (op bF) aMpt :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
    have hright : pt M₂.left.obj
        (((Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp
            (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left iν.left)
          gStack.left).app ⟨op bF⟩).toFunctor.obj xL) =
        g.left.hom.app (op bF) aM₁pt :=
      hg_app (((Pseudofunctor.StrongTrans.vcomp
        (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left iν.left).app
        ⟨op bF⟩).toFunctor.obj xL)
    have heqψ : ψ.app (op bF) aMpt =
        M₂.left.obj.map s.op
          (jB.app (op (Spec (B.residueField (genericPoint B))))
            (B.fromSpecResidueField (genericPoint B))) := by
      calc ψ.app (op bF) aMpt
          = pt M₂.left.obj
              (((π_W.left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ)).app ⟨op bF⟩).toFunctor.obj xL) :=
            hleft.symm
        _ = pt M₂.left.obj
              (((Pseudofunctor.StrongTrans.vcomp
                (Pseudofunctor.StrongTrans.vcomp
                  (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left iν.left)
                gStack.left).app ⟨op bF⟩).toFunctor.obj xL) := hmodpt
        _ = g.left.hom.app (op bF) aM₁pt := hright
        _ = M₂.left.obj.map s.op
              (jB.app (op (Spec (B.residueField (genericPoint B))))
                (B.fromSpecResidueField (genericPoint B))) := heq
    refine ⟨Points.mk ⟨bF, hFspec, aMpt⟩, ?_⟩
    rw [Points.map_mk, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨bF, hFspec, 𝟙 bF, s, ?_⟩
    simpa using heqψ
  have hclosure : closure (Set.range (Points.map ψ)) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hgenB]
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
  exact dense_iff_closure_eq.mpr hclosure

/-- The lower map in the coarse-open square is dominant once the normalization-to-target map
has dense point range. -/
@[blueprint "contracted_image.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_dominance"]
theorem genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreDominance {K : Type u}
    [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π_W : StackOver.Hom (νM₁.sourceWhole.W.toStackOver νM₁.source) (StackOver.ofAlgSpace M))
    (V : Scheme.{u}) [IsIntegral V] [IsAffine V] (jV : yoneda.obj V ⟶ M.left.obj)
    (hDM : IsDeligneMumford νM₁.sourceWhole.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hCoarse : coarseModuliSpaceDMStack (νM₁.sourceWhole.W.toStackOver νM₁.source)
      hDM hSep hFT M.left π_W.left)
    (hjV_open : (@IsOpenImmersion).presheaf jV)
    (hjV_dense : DenseRange (Points.map jV))
    (ψ : M.left.obj ⟶ M₂.left.obj)
    (hψmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π_W.left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ))
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp
          (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left)
        gStack.left)))
    (V_B : Scheme.{u}) [IsIntegral V_B] (i : V_B ⟶ V) (hi : IsOpenImmersion i) (f : V_B ⟶ B)
    (hsq : yoneda.map i ≫ jV ≫ ψ = yoneda.map f ≫ jB)
    (hg_dense : DenseRange (Points.map g.left.hom)) :
    IsDominant f :=
  coarseGenericFibreDominance_of_denseRange_psi jB hjB_open hjB_dense jV hjV_open hjV_dense ψ
    (coarseGenericFibreDominance_denseRange_psi M₁ M₂ B jB hjB_dense MW₁ νM₁ g gStack hg_eq
      R F e M π_W ψ hψmod)
    i hi f hsq

end HodgeAtoms.Stack
