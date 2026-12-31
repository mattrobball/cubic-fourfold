module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.fundamental_class_single
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.closed_pushforward_class
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
public import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.closed_substack_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift.api
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_integral
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
public import HodgeAtoms.Nodes.def.stack_layer.stack_points_map
public import HodgeAtoms.Nodes.def.stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.disjoint_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v

theorem chowProperPushforward_range_of_fieldPoints_mem
    {K : Type u} [Field K]
    {M P : StackOver (Spec (CommRingCat.of K))}
    (hM : IsSeparatedDMFiniteType M) (hP : IsSeparatedDMFiniteType P)
    (f : StackOver.Hom M P) (hf : IsProperMorphismDMStacks hM hP f)
    (Z : ClosedSubstack P.X)
    (hZ : IsSeparatedDMFiniteType (Z.toStackOver P))
    (himg : ∀ (a : StackFieldPoint M.X.toSchPseudofunctor),
      Z.objects.prop ⟨op a.S⟩ ((f.left.app ⟨op a.S⟩).toFunctor.obj a.x))
    (k : ℤ) (c : rationalChowGroup M.X k) :
    let hZi := closedSubstack_inclusionOver_isProper hP Z hZ
    ∃ z : rationalChowGroup (Z.toStackOver P).X k,
      chowProperPushforward K k hZ hP (Z.inclusionOver P) hZi z =
        chowProperPushforward K k hM hP f hf c := by
  classical
  intro hZi
  let S : Submodule ℚ (rationalChowGroup P.X k) :=
    LinearMap.range (chowProperPushforward K k hZ hP (Z.inclusionOver P) hZi)
  have hgen : ∀ (w : {W : IntegralClosedSubstack M //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      chowProperPushforward K k hM hP f hf
        ((rationalChowQuotientComparison M hM k).exists.choose
          (Submodule.Quotient.mk (Finsupp.single w 1))) ∈ S := by
    intro w
    obtain ⟨V, r, d, hr, hcompIso, hdense, hdeg, hpush, hpush0⟩ :=
      cyclePushforward_single_spec hM hP f hf k w
    by_cases hVdim : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · -- All field points of `V` lie in `Z`.
      have hVZ : V.W ≤ Z := by
        let φW : StackOver.Hom (w.1.W.toStackOver M) P :=
          Over.homMk ((w.1.W.inclusionOver M).left.vcomp f.left) (by
            change ((w.1.W.inclusionOver M).left.vcomp f.left).vcomp P.toBase =
              (w.1.W.toStackOver M).toBase
            have hAssoc := HodgeAtoms.Stack.strongTrans_vcomp_assoc
              (𝔅 := LocallyDiscrete Scheme.{u}ᵒᵖ)
              (w.1.W.inclusionOver M).left f.left P.toBase
            rw [hAssoc]
            have hf := Over.w f
            have hinc := Over.w (w.1.W.inclusionOver M)
            change f.left.vcomp P.toBase = M.toBase at hf
            change (w.1.W.inclusionOver M).left.vcomp M.toBase =
              (w.1.W.toStackOver M).toBase at hinc
            rw [hf, hinc])
        have hfield : ∀ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
            Z.objects.prop ⟨op a.S⟩ ((φW.left.app ⟨op a.S⟩).toFunctor.obj a.x) := by
          intro a
          let aM : StackFieldPoint M.X.toSchPseudofunctor :=
            ⟨a.S, a.isSpecOfField,
              ((w.1.W.inclusionOver M).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
          exact himg aM
        have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
            (x : w.1.W.toStack.toSchPseudofunctor.obj T),
            Z.objects.prop T ((φW.left.app T).toFunctor.obj x) :=
          IntegralClosedSubstack.map_mem_of_fieldPoints w.1 φW.left Z hfield
        let rZ : StackOver.Hom (w.1.W.toStackOver M) (Z.toStackOver P) :=
          Z.liftOverStack φW hmem
        have hrZ : rZ.left.vcomp (Z.inclusionOver P).left = φW.left :=
          ClosedSubstack.liftOverStack_comp Z φW hmem
        have hcommZ : Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶
              (Z.toStackOver P).X.toSchPseudofunctor from rZ.left) ≫
            (show (Z.toStackOver P).X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor from
              (Z.inclusionOver P).left)) ≅
          ((show w.1.W.toStack.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from
              (w.1.W.inclusionOver M).left) ≫
            (show M.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor from f.left))) := by
          refine ⟨eqToIso ?_⟩
          exact hrZ
        exact reducedImage_le_of_closedSubstack w.1 f V r hcompIso hdense Z rZ hcommZ
      -- Restrict the integral closed substack `V` to `Z`.
      set wW : ClosedSubstack (Z.toStackOver P).X :=
        V.W.inverseImage (Z.inclusionOver P).left with hwW
      have hmemZ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x : V.W.toStack.toSchPseudofunctor.obj T),
          Z.objects.prop T ((V.W.inclusionOver P).left.app T |>.toFunctor.obj x) := by
        intro T x
        exact (ClosedSubstack.le_iff.mp hVZ) T _ x.property
      let liftLeft : StackInGroupoids.Hom V.W.toStack Z.toStack :=
        ClosedSubstack.lift Z (V.W.inclusionOver P).left hmemZ
      have hlift_comp : liftLeft.vcomp (Z.inclusionOver P).left =
          (V.W.inclusionOver P).left :=
        ClosedSubstack.lift_comp_inclusion Z (V.W.inclusionOver P).left hmemZ
      let ell : StackOver.Hom (V.W.toStackOver P) (Z.toStackOver P) :=
        Over.homMk liftLeft (by
          change Pseudofunctor.StrongTrans.vcomp liftLeft
            (Pseudofunctor.StrongTrans.vcomp (Z.inclusionOver P).left P.toBase) =
            Pseudofunctor.StrongTrans.vcomp (V.W.inclusionOver P).left P.toBase
          rw [← HodgeAtoms.Stack.strongTrans_vcomp_assoc liftLeft
            (Z.inclusionOver P).left P.toBase, hlift_comp]
          rfl)
      have hmemW : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x : V.W.toStack.toSchPseudofunctor.obj T),
          wW.objects.prop T (ell.left.app T |>.toFunctor.obj x) := by
        intro T x
        rw [show wW.objects.prop T _ ↔ V.W.objects.prop T
          (((Z.inclusionOver P).left.app T).toFunctor.obj
            ((ell.left.app T).toFunctor.obj x)) from
          ClosedSubstack.mem_inverseImage_iff V.W (Z.inclusionOver P).left T _]
        have hobj : ((Z.inclusionOver P).left.app T).toFunctor.obj
            ((ell.left.app T).toFunctor.obj x) =
            ((V.W.inclusionOver P).left.app T).toFunctor.obj x := by
          exact congrArg (fun ψ : StackInGroupoids.Hom V.W.toStack P.X =>
            (ψ.app T).toFunctor.obj x) hlift_comp
        rw [hobj]
        exact x.property
      let e2 : StackOver.Hom (V.W.toStackOver P)
          (wW.toStackOver (Z.toStackOver P)) :=
        wW.liftOverStack ell hmemW
      have hFull : ∀ T, (ell.left.app T).toFunctor.Full := by
        intro T
        let F : CategoryTheory.Functor
            (V.W.objects.prop T).FullSubcategory
            (Z.objects.prop T).FullSubcategory :=
          (Z.objects.prop T).lift (V.W.objects.prop T).ι (fun x => hmemZ T x)
        have hF : F = (ell.left.app T).toFunctor := rfl
        rw [← hF]
        refine ⟨fun {a b} g => ?_⟩
        haveI : CategoryTheory.Functor.Full (V.W.objects.prop T).ι := inferInstance
        haveI : CategoryTheory.Functor.Faithful (V.W.objects.prop T).ι := inferInstance
        refine ⟨(V.W.objects.prop T).ι.preimage g.hom, ?_⟩
        apply CategoryTheory.ObjectProperty.hom_ext (P := Z.objects.prop T)
        exact (V.W.objects.prop T).ι.map_preimage g.hom
      have hFaith : ∀ T, (ell.left.app T).toFunctor.Faithful := by
        intro T
        let F : CategoryTheory.Functor
            (V.W.objects.prop T).FullSubcategory
            (Z.objects.prop T).FullSubcategory :=
          (Z.objects.prop T).lift (V.W.objects.prop T).ι (fun x => hmemZ T x)
        have hF : F = (ell.left.app T).toFunctor := rfl
        rw [← hF]
        refine ⟨fun {a b} f₁ f₂ hEq => ?_⟩
        haveI : CategoryTheory.Functor.Faithful (V.W.objects.prop T).ι := inferInstance
        exact (V.W.objects.prop T).ι.map_injective
          (congrArg (fun g : F.obj a ⟶ F.obj b => g.hom) hEq)
      have hEss : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x : (Z.toStackOver P).X.toSchPseudofunctor.obj T),
          wW.objects.prop T x →
          ∃ w : V.W.toStack.toSchPseudofunctor.obj T,
            Nonempty ((ell.left.app T).toFunctor.obj w ≅ x) := by
        intro T x hx
        have hxV : V.W.objects.prop T
            (((Z.inclusionOver P).left.app T).toFunctor.obj x) :=
          (ClosedSubstack.mem_inverseImage_iff V.W (Z.inclusionOver P).left T x).mp hx
        let w : V.W.toStack.toSchPseudofunctor.obj T := ⟨x.obj, hxV⟩
        refine ⟨w, ?_⟩
        refine ⟨?_⟩
        have hobj : (((ell.left.app T).toFunctor.obj w).obj) = x.obj := by
          have hcomp := congrArg (fun ψ : StackInGroupoids.Hom V.W.toStack P.X =>
            (ψ.app T).toFunctor.obj w) hlift_comp
          have hR : ((V.W.inclusionOver P).left.app T).toFunctor.obj w = x.obj := rfl
          have hL : ((Pseudofunctor.StrongTrans.vcomp liftLeft
              (Z.inclusionOver P).left).app T).toFunctor.obj w =
              ((ell.left.app T).toFunctor.obj w).obj := rfl
          exact hL.symm.trans (hcomp.trans hR)
        exact (CategoryTheory.ObjectProperty.isoMk (P := Z.objects.prop T) (eqToIso hobj))
      have hphi : e2.left.IsFiberwiseEquiv :=
        ClosedSubstack.liftOverStack_isFiberwiseEquiv wW ell hmemW hFull hFaith hEss
      clear_value wW
      obtain ⟨J, hJW⟩ := integralClosedSubstack_of_fiberwiseEquiv V hZ.2.1 hZ.2.2 hZ.1
        wW e2.left hphi
      have hJWinv : J.W = V.W.inverseImage (Z.inclusionOver P).left :=
        hJW.trans hwW
      clear hwW
      subst wW
      have hJdim : J.dimension = V.dimension := by
        haveI : ∀ b, (e2.left.app b).toFunctor.IsEquivalence := fun b =>
          (StackInGroupoids.Hom.isFiberwiseEquiv_iff e2.left).mp hphi b.as.unop
        obtain ⟨UJ, q, hqE, hqS⟩ := J.etaleAtlas_exists
        let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e2.left
        let ψ : StackInGroupoids.Hom J.W.toStack V.W.toStack := eqv.inv
        have hψ : ψ.IsFiberwiseEquiv := by
          rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
          intro S
          have h := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app e2.left
            ⟨op S⟩
          have h' : ψ.app ⟨op S⟩ =
              (e2.left.app ⟨op S⟩).toFunctor.inv.toCatHom := h
          rw [h']
          exact CategoryTheory.Functor.isEquivalence_inv
            (e2.left.app ⟨op S⟩).toFunctor
        let PEt : MorphismProperty Scheme.{u} := fun {X Y} f => Etale f
        let PSurj : MorphismProperty Scheme.{u} := fun {X Y} f => Surjective f
        have hψE : IsRepresentableWith (HoldsViaSome @Etale) ψ :=
          isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
            (P := PEt) (fun S => inferInstance) ψ hψ
        have hψS : IsRepresentableWith (HoldsViaSome @Surjective) ψ :=
          isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
            (P := PSurj) (fun S => inferInstance) ψ hψ
        let q'' : StackInGroupoids.Hom (schemeStack UJ) V.W.toStack :=
          Pseudofunctor.StrongTrans.vcomp q ψ
        have hq''E : IsRepresentableWith (HoldsViaSome @Etale) q'' :=
          compositionRepresentableEtale q ψ hqE hψE
        have hq''S : IsRepresentableWith (HoldsViaSome @Surjective) q'' :=
          compositionRepresentableSurjective q ψ hqE hqS hψS
        have h1 := J.dimension_eq_atlas UJ q hqE hqS
        have h2 := V.dimension_eq_atlas UJ q'' hq''E hq''S
        exact h1.symm.trans h2
      have hJdim' : J.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := by
        rw [hJdim]; exact hVdim
      -- Pushforward of `J` lands on the class of `V`.
      obtain ⟨V', hV'dim, e', he'Equiv, he'Comm, hV'push⟩ :=
        chowProperPushforward_closedImmersion_integralClass
          hZ hP (Z.inclusionOver P) (Z.isClosedImmersion) hZi J k hJdim'
      have hsurj_e' : Function.Surjective (stackPointsMap e'.left) := by
        intro q
        induction q using Quot.ind with
        | mk b =>
          haveI : (e'.left.app ⟨op b.S⟩).toFunctor.IsEquivalence :=
            (StackInGroupoids.Hom.isFiberwiseEquiv_iff e'.left).mp he'Equiv b.S
          let F := (e'.left.app ⟨op b.S⟩).toFunctor
          let w : J.W.toStack.toSchPseudofunctor.obj ⟨op b.S⟩ := F.objPreimage b.x
          refine ⟨(Quot.mk _ ⟨b.S, b.isSpecOfField, w⟩ :
            dmFiniteTypeProperStacks.points J.W.toStack), ?_⟩
          refine ((stackPointsMap_mk e'.left b.S b.isSpecOfField w).trans ?_)
          apply Quot.sound
          refine ⟨b.S, b.isSpecOfField, 𝟙 b.S, 𝟙 b.S, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso
              (V'.W.toStack.toSchPseudofunctor.mapId (.mk (op b.S)))).app _ ≪≫
            (F.objObjPreimageIso b.x) ≪≫
            ((Cat.Hom.toNatIso
              (V'.W.toStack.toSchPseudofunctor.mapId (.mk (op b.S)))).app _).symm
      have hdense_e' : @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
          {y | ∃ a : StackFieldPoint J.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField,
                (e'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
        letI : TopologicalSpace (dmFiniteTypeProperStacks.points V'.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology V'.W.toStack
        have hset : {y : dmFiniteTypeProperStacks.points V'.W.toStack |
            ∃ a : StackFieldPoint J.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField,
                  (e'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} = Set.univ := by
          apply Set.eq_univ_of_forall
          intro y
          obtain ⟨p, hp⟩ := hsurj_e' y
          induction p using Quot.ind with
          | mk a =>
            refine ⟨a, ?_⟩
            rw [← hp]
            exact stackPointsMap_mk e'.left a.S a.isSpecOfField a.x
        rw [hset]
        exact dense_univ
      let φJ : StackOver.Hom (J.W.toStackOver (Z.toStackOver P)) P :=
        Over.homMk ((J.W.inclusionOver (Z.toStackOver P)).left.vcomp
          (Z.inclusionOver P).left) (by
          change ((J.W.inclusionOver (Z.toStackOver P)).left.vcomp
            (Z.inclusionOver P).left).vcomp P.toBase =
            (J.W.toStackOver (Z.toStackOver P)).toBase
          have hAssoc := HodgeAtoms.Stack.strongTrans_vcomp_assoc
            (𝔅 := LocallyDiscrete Scheme.{u}ᵒᵖ)
            (J.W.inclusionOver (Z.toStackOver P)).left (Z.inclusionOver P).left P.toBase
          rw [hAssoc]
          have hzi := Over.w (Z.inclusionOver P)
          have hji := Over.w (J.W.inclusionOver (Z.toStackOver P))
          change (Z.inclusionOver P).left.vcomp P.toBase = (Z.toStackOver P).toBase at hzi
          change (J.W.inclusionOver (Z.toStackOver P)).left.vcomp
            (Z.toStackOver P).toBase =
            (J.W.toStackOver (Z.toStackOver P)).toBase at hji
          rw [hzi, hji])
      have hmemV : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x : J.W.toStack.toSchPseudofunctor.obj T),
          V.W.objects.prop T ((φJ.left.app T).toFunctor.obj x) := by
        intro T x
        have hxInv : (V.W.inverseImage (Z.inclusionOver P).left).objects.prop T
            (((J.W.inclusionOver (Z.toStackOver P)).left.app T).toFunctor.obj x) := by
          rw [← hJWinv]
          exact x.property
        have hxW := (ClosedSubstack.mem_inverseImage_iff V.W
          (Z.inclusionOver P).left T _).mp hxInv
        have hobj : (φJ.left.app T).toFunctor.obj x =
            ((Z.inclusionOver P).left.app T).toFunctor.obj
              (((J.W.inclusionOver (Z.toStackOver P)).left.app T).toFunctor.obj x) := rfl
        rw [hobj]
        exact hxW
      let rV : StackOver.Hom (J.W.toStackOver (Z.toStackOver P))
          (V.W.toStackOver P) :=
        V.W.liftOverStack φJ hmemV
      have hcommV : Nonempty (((show J.W.toStack.toSchPseudofunctor ⟶
            V.W.toStack.toSchPseudofunctor from rV.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor from
            (V.W.inclusionOver P).left)) ≅
        ((show J.W.toStack.toSchPseudofunctor ⟶
              (Z.toStackOver P).X.toSchPseudofunctor from
            (J.W.inclusionOver (Z.toStackOver P)).left) ≫
          (show (Z.toStackOver P).X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor from
            (Z.inclusionOver P).left))) := by
        refine ⟨eqToIso ?_⟩
        exact ClosedSubstack.liftOverStack_comp V.W φJ hmemV
      have hV'W : V'.W = V.W := by
        have hle1 : V'.W ≤ V.W :=
          reducedImage_le_of_closedSubstack J (Z.inclusionOver P) V' e' he'Comm
            hdense_e' V.W rV hcommV
        have hfinite : V.dimension < ⊤ := by
          rw [hVdim.1]
          change (↑(k.toNat : ℕ∞) : WithBot ℕ∞) < (↑(⊤ : ℕ∞) : WithBot ℕ∞)
          exact WithBot.coe_lt_coe.mpr (ENat.coe_lt_top _)
        have hdimle : V.dimension ≤ V'.dimension := by
          rw [hVdim.1, hV'dim]
        have hEqInt : V' = V :=
          closedSubstack_eq_of_le_of_dimension_le V' V hle1 hfinite hdimle
        exact congrArg IntegralClosedSubstack.W hEqInt
      have hclassEq : chowProperPushforward K k hZ hP (Z.inclusionOver P) hZi
          (closedSubstackFundamentalChowClass (Z.toStackOver P) hZ J.W k) =
          closedSubstackFundamentalChowClass P hP V.W k := by
        rw [hV'W] at hV'push
        exact hV'push
      have hcycle := hpush hVdim
      have hcoef : (d : ℚ) * (genericStabilizerOrder P V : ℚ) /
            (genericStabilizerOrder M w.1 : ℚ) =
          (d : ℚ) * (genericStabilizerOrder P V : ℚ) /
            (genericStabilizerOrder M w.1 : ℚ) := rfl
      have hstep :
          chowProperPushforward K k hM hP f hf
            ((rationalChowQuotientComparison M hM k).exists.choose
              (Submodule.Quotient.mk (Finsupp.single w 1))) =
            chowProperPushforward K k hZ hP (Z.inclusionOver P) hZi
              (((d : ℚ) * (genericStabilizerOrder P V : ℚ) /
                  (genericStabilizerOrder M w.1 : ℚ)) •
                closedSubstackFundamentalChowClass (Z.toStackOver P) hZ J.W k) := by
        rw [chowProperPushforward_cycleClass hM hP f hf k]
        rw [hcycle]
        let q : ℚ := (d : ℚ) * (genericStabilizerOrder P V : ℚ) /
          (genericStabilizerOrder M w.1 : ℚ)
        have hsingle0 :
            (Finsupp.single ⟨V, hVdim⟩ q :
              rationalCycleGroupDMStack P hP.1 hP.2.1 hP.2.2 k) =
            q • Finsupp.single ⟨V, hVdim⟩ 1 := by
          ext w'
          simp [Finsupp.single_apply]
        have hsingle :
            (rationalChowQuotientComparison P hP k).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨V, hVdim⟩ q)) =
            q • (rationalChowQuotientComparison P hP k).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨V, hVdim⟩ 1)) := by
          rw [hsingle0, Submodule.Quotient.mk_smul, map_smul]
        rw [hsingle]
        rw [← closedSubstackFundamentalChowClass_eq_quotient_single hP V k hVdim]
        rw [map_smul, hclassEq]
      exact LinearMap.mem_range.mpr ⟨_, hstep.symm⟩
    · have hcycle0 := hpush0 hVdim
      have hzero :
          chowProperPushforward K k hM hP f hf
            ((rationalChowQuotientComparison M hM k).exists.choose
              (Submodule.Quotient.mk (Finsupp.single w 1))) = 0 := by
        rw [chowProperPushforward_cycleClass hM hP f hf k, hcycle0]
        simp
      exact LinearMap.mem_range.mpr ⟨0, by rw [map_zero, ← hzero]⟩
  -- Every rational Chow class is a linear combination of the single generators.
  have hsingle_mem : ∀ (w : {W : IntegralClosedSubstack M //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (a : ℚ),
      chowProperPushforward K k hM hP f hf
        ((rationalChowQuotientComparison M hM k).exists.choose
          (Submodule.Quotient.mk (Finsupp.single w a))) ∈ S := by
    intro w a
    have h1 : (Finsupp.single w a : rationalCycleGroupDMStack M hM.1 hM.2.1 hM.2.2 k) =
        a • Finsupp.single w 1 := by
      ext w'
      simp [Finsupp.single_apply]
    rw [h1]
    have hlin :
        chowProperPushforward K k hM hP f hf
          ((rationalChowQuotientComparison M hM k).exists.choose
            (Submodule.Quotient.mk (a • Finsupp.single w 1))) =
        a • chowProperPushforward K k hM hP f hf
          ((rationalChowQuotientComparison M hM k).exists.choose
            (Submodule.Quotient.mk (Finsupp.single w 1))) := by
      rw [Submodule.Quotient.mk_smul, map_smul, map_smul]
    rw [hlin]
    exact S.smul_mem a (hgen w)
  have hmem_all : ∀ α : rationalCycleGroupDMStack M hM.1 hM.2.1 hM.2.2 k,
      chowProperPushforward K k hM hP f hf
        ((rationalChowQuotientComparison M hM k).exists.choose
          (Submodule.Quotient.mk α)) ∈ S := by
    intro α
    induction α using Finsupp.induction with
    | zero =>
      simp [map_zero]
    | single_add w a f' hw ha ih =>
      have hadd :
          chowProperPushforward K k hM hP f hf
            ((rationalChowQuotientComparison M hM k).exists.choose
              (Submodule.Quotient.mk (Finsupp.single w a + f'))) =
          chowProperPushforward K k hM hP f hf
            ((rationalChowQuotientComparison M hM k).exists.choose
              (Submodule.Quotient.mk (Finsupp.single w a))) +
          chowProperPushforward K k hM hP f hf
            ((rationalChowQuotientComparison M hM k).exists.choose
              (Submodule.Quotient.mk f')) := by
        rw [Submodule.Quotient.mk_add, map_add, map_add]
      rw [hadd]
      exact S.add_mem (hsingle_mem w a) ih
  obtain ⟨q, hq⟩ := (rationalChowQuotientComparison M hM k).exists.choose.surjective c
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective
    (p := rationalEquivalenceSubspace K M hM k) q
  have hmem := hmem_all α
  rw [← hα] at hq
  rw [← hq]
  exact LinearMap.mem_range.mp hmem

end HodgeAtoms
