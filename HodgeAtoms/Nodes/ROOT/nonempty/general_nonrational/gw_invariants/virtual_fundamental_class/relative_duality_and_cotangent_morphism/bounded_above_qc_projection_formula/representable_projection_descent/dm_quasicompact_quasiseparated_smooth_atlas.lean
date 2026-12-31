module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import Mathlib.CategoryTheory.Triangulated.Adjunction
import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- A quasi-compact Deligne–Mumford stack admits a qcqs scheme atlas. -/
@[blueprint "dm_quasicompact_quasiseparated_smooth_atlas"]
theorem dmQuasicompactQuasiseparatedSmoothAtlas
    (S : StackInGroupoids.{u}) (hS : IsDeligneMumford S)
    (_compact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S)) :
    ∃ A : SmoothAtlas S.toSchPseudofunctor, CompactSpace A.U ∧ QuasiSeparatedSpace A.U := by
  obtain ⟨U, p, hpEtale, hpSurj⟩ := hS.exists_etale_atlas
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨hpEtale.1, hpEtale.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hpEtale.2.2 T t
    exact ⟨R, π, inferInstance⟩
  let A : SmoothAtlas S.toSchPseudofunctor := ⟨U, p, hpSmooth, hpSurj⟩
  have hCompactAtlas : ∃ A' : SmoothAtlas S.toSchPseudofunctor,
      CompactSpace A'.U ∧ QuasiSeparatedSpace A'.U := by
    classical
    let _ := _compact
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points S) :=
      dmFiniteTypeProperStacks.pointsTopology S
    obtain ⟨_, hfOpen, hfSurj⟩ := points_atlas_and_space_agreement.2 A
    let f : A.U → dmFiniteTypeProperStacks.points S :=
      dmFiniteTypeProperStacks.pointOfScheme S A.U A.map
    have hcover : Set.univ ⊆ ⋃ V : A.U.affineOpens, f '' (V.1 : Set A.U) := by
      intro x _
      obtain ⟨u, rfl⟩ := hfSurj x
      have hu : u ∈ ⨆ V : A.U.affineOpens, V.1 := by
        rw [iSup_affineOpens_eq_top]
        trivial
      obtain ⟨V, hVu⟩ := TopologicalSpace.Opens.mem_iSup.mp hu
      exact Set.mem_iUnion.mpr ⟨V, ⟨u, hVu, rfl⟩⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun V : A.U.affineOpens => f '' (V.1 : Set A.U))
      (fun V => hfOpen _ V.1.isOpen) hcover
    let J := {V : A.U.affineOpens // V ∈ t}
    have : Finite J := t.finite_toSet.to_subtype
    let g : J → Scheme.{u} := fun V => V.1.1.toScheme
    let W : Scheme.{u} := ∐ g
    let Wcover : W.OpenCover := AlgebraicGeometry.sigmaOpenCover g
    have : Finite Wcover.I₀ := inferInstanceAs (Finite J)
    have hWcoverCompact (i : Wcover.I₀) : CompactSpace (Wcover.X i) := by
      rw [show Wcover.X i = g i from rfl]
      infer_instance
    have hWcompact : CompactSpace W := Wcover.compactSpace
    have hWqs : QuasiSeparatedSpace W := by
      apply Scheme.quasiSeparatedSpace_of_isOpenCover
        (fun i => (Wcover.f i).opensRange) Wcover.isOpenCover_opensRange
      · intro i
        have : IsAffine (Wcover.X i) := by
          rw [show Wcover.X i = g i from rfl]
          infer_instance
        exact isAffineOpen_opensRange (Wcover.f i)
      · intro i j
        by_cases hij : i = j
        · subst j
          letI := hWcoverCompact i
          have hrange : IsCompact (Set.range (Wcover.f i)) := isCompact_range (Wcover.f i).continuous
          simpa [Scheme.Hom.opensRange] using hrange
        · have hdisjoint : Disjoint (Wcover.f i).opensRange (Wcover.f j).opensRange := by
            simpa [Wcover, AlgebraicGeometry.sigmaOpenCover, W] using
              disjoint_opensRange_sigmaι g i j hij
          have hdisjointSet : Disjoint ((Wcover.f i).opensRange : Set W)
              ((Wcover.f j).opensRange : Set W) := TopologicalSpace.Opens.coe_disjoint.mpr hdisjoint
          have hEmpty := Set.disjoint_iff_inter_eq_empty.mp hdisjointSet
          rw [hEmpty]
          exact isCompact_empty
    let ι : W ⟶ A.U := Limits.Sigma.desc fun V => V.1.1.ι
    have hιEtale : Etale ι := by
      rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) Wcover]
      intro i
      have hcomp : Wcover.f i ≫ ι = i.1.1.ι := by
        simp [ι, Wcover, AlgebraicGeometry.sigmaOpenCover, W]
      rw [hcomp]
      infer_instance
    let st : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)
    let map' : (schemeStack W).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp st A.map
    have hstEtale : IsRepresentableWith (HoldsViaSome @Etale) st :=
      schemeMap_isRepresentableWith ι hιEtale
    have hMapSmooth : IsRepresentableWith (HoldsViaSome @Smooth) map' :=
      compositionRepresentableEtaleSmooth st A.map hstEtale hpSmooth
    let X₀ := S
    -- Helper: equivalence relation and lifting for `StackPoints`
    have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
      intro S hS
      obtain ⟨K, hK, ⟨e⟩⟩ := hS
      let _ := hK.toField
      let e : S ≅ Spec (CommRingCat.of K) := e
      refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
      rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
        Subsingleton.elim (e.hom a) (e.hom b)]
    have hpullIso : ∀ {S₁ S₂ S₃ : Scheme.{u}} (f₁ : S₁ ⟶ S₂) (f₂ : S₂ ⟶ S₃)
        (x : X₀.toSchPseudofunctor.obj (.mk (op S₃))),
        (X₀.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
          ((X₀.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj x) ≅
        (X₀.toSchPseudofunctor.map (f₁ ≫ f₂).op.toLoc).toFunctor.obj x := fun f₁ f₂ x =>
      (Cat.Hom.toNatIso (X₀.toSchPseudofunctor.mapComp f₂.op.toLoc f₁.op.toLoc)).symm.app x
    have hschemeNat : ∀ {U S : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X₀)
        (v : S ⟶ U),
        (X₀.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          ((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) ≅
        (p.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨v⟩⟩) := by
      intro U S p v
      refine (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).symm.app
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) ≪≫
        (p.app (.mk (op S))).toFunctor.mapIso
          (eqToIso (congrArg (fun m : S ⟶ U => (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩))
            (Category.comp_id v)))
    have hrelEquiv : Equivalence (fun a b : StackFieldPoint X₀.toSchPseudofunctor =>
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
          Nonempty ((X₀.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
            (X₀.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) := by
      refine ⟨fun a => ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
        fun ⟨L, hL, i, j, ⟨e⟩⟩ => ⟨L, hL, j, i, ⟨e.symm⟩⟩, ?_⟩
      rintro a b c ⟨L₁, hL₁, i₁, j₁, ⟨e₁⟩⟩ ⟨L₂, hL₂, i₂, j₂, ⟨e₂⟩⟩
      have : Subsingleton b.S := (hfield b.isSpecOfField).1
      have : Nonempty L₁ := (hfield hL₁).2
      have : Nonempty L₂ := (hfield hL₂).2
      have : Surjective j₁ := ⟨fun _ => ⟨Classical.arbitrary L₁, Subsingleton.elim _ _⟩⟩
      have : Surjective (pullback.snd j₁ i₂) := inferInstance
      obtain ⟨p, -⟩ := (pullback.snd j₁ i₂).surjective (Classical.arbitrary L₂)
      let P : Scheme.{u} := pullback j₁ i₂
      let L : Scheme.{u} := Spec (P.residueField p)
      have hL : IsSpecOfField L := ⟨P.residueField p, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let k₁ : L ⟶ L₁ := P.fromSpecResidueField p ≫ pullback.fst j₁ i₂
      let k₂ : L ⟶ L₂ := P.fromSpecResidueField p ≫ pullback.snd j₁ i₂
      have hcond : k₁ ≫ j₁ = k₂ ≫ i₂ := by simp only [k₁, k₂, Category.assoc, pullback.condition]
      refine ⟨L, hL, k₁ ≫ i₁, k₂ ≫ j₂, ⟨?_⟩⟩
      exact (hpullIso k₁ i₁ a.x).symm ≪≫
        (X₀.toSchPseudofunctor.map k₁.op.toLoc).toFunctor.mapIso e₁ ≪≫
        hpullIso k₁ j₁ b.x ≪≫
        eqToIso (by rw [hcond]) ≪≫
        (hpullIso k₂ i₂ b.x).symm ≪≫
        (X₀.toSchPseudofunctor.map k₂.op.toLoc).toFunctor.mapIso e₂ ≪≫
        hpullIso k₂ j₂ c.x
    have hquot_exact : ∀ {a b : StackFieldPoint X₀.toSchPseudofunctor},
        (Quot.mk _ a : StackPoints X₀) = Quot.mk _ b →
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
          Nonempty ((X₀.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
            (X₀.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
      intro a b h
      have hgen := Quot.eq.1 h
      clear h
      induction hgen with
      | rel _ _ hr => exact hr
      | refl _ => exact hrelEquiv.refl _
      | symm _ _ _ ih => exact hrelEquiv.symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact hrelEquiv.trans ih₁ ih₂
    -- Show `map'` is representable with smooth and surjective projections.
    have hrep : ∀ (T : Scheme.{u}) (q : (schemeStack T).toSchPseudofunctor.StrongTrans X₀.toSchPseudofunctor),
        ∃ R' : SpaceRep map' q,
          HoldsViaSome @Smooth R'.toBase ∧ HoldsViaSome @Surjective R'.toBase := by
      intro T q
      obtain ⟨R, π, hsm⟩ := A.isSmooth.2.2 T q
      let P : SchemePresheaf.{u} := pullback R.toSource (yoneda.map ι)
      have hP : IsAlgebraicSpace P :=
        isAlgebraicSpace_pullback R.toSource (yoneda.map ι) R.isAlgebraicSpace
          (IsAlgebraicSpace.yoneda_obj W) (IsAlgebraicSpace.yoneda_obj A.U)
      let p₁ : P ⟶ R.space := pullback.fst R.toSource (yoneda.map ι)
      let p₂ : P ⟶ yoneda.obj W := pullback.snd R.toSource (yoneda.map ι)
      let mk : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, F.obj b →
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
      have hcond : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b),
          R.toSource.app b (p₁.app b z) = p₂.app b z ≫ ι := fun b z =>
        ConcreteCategory.congr_hom (congr_app (pullback.condition (f := R.toSource) (g := yoneda.map ι)) b) z
      have efst : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b),
          (st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b z)) = ((R.equiv b).obj (mk (p₁.app b z))).fst := by
        intro b z
        apply pt_injective (P := yoneda.obj A.U)
        exact (hcond b z).symm
      let E (b : Scheme.{u}ᵒᵖ) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
          CategoricalPullback (map'.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
        { obj := fun z =>
            let pz := pt P (T := b.unop) z
            ⟨mk (p₂.app b pz), ((R.equiv b).obj (mk (p₁.app b pz))).snd,
              (A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (efst b pz)) ≪≫
                ((R.equiv b).obj (mk (p₁.app b pz))).iso⟩
          map := fun {z₁ z₂} k => by
            have hz : z₁ = z₂ := pt_injective (P := P) (hom_eq P k)
            subst hz; exact 𝟙 _
          map_id := fun _ => rfl
          map_comp := fun {z₁ z₂ z₃} k₁ k₂ => by
            have h₁ : z₁ = z₂ := pt_injective (P := P) (hom_eq P k₁)
            have h₂ : z₂ = z₃ := pt_injective (P := P) (hom_eq P k₂)
            subst h₁; subst h₂; simp }
      have hEequiv (b : Scheme.{u}ᵒᵖ) : (E b).IsEquivalence := by
        have : (R.equiv b).IsEquivalence := R.isEquivalence b
        have hpb := (Types.isPullback_iff _ _ _ _).1
          ((IsPullback.of_hasPullback R.toSource (yoneda.map ι)).app b)
        have subP : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj (.mk (op b.unop))} (k₁ k₂ : M ⟶ N), k₁ = k₂ :=
          fun k₁ k₂ => Subsingleton.elim k₁ k₂
        have subW : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj (.mk (op b.unop))} (k₁ k₂ : M ⟶ N),
            k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
        have subT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op b.unop))} (k₁ k₂ : M ⟶ N),
            k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
        have subU : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A.U)).obj (.mk (op b.unop))} (k₁ k₂ : M ⟶ N),
            k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
        refine
          { faithful := ⟨fun _ => subP _ _⟩
            full := ⟨fun {z₁ z₂} k => ?_⟩
            essSurj := ⟨fun d => ?_⟩ }
        · have h2 : p₂.app b (pt P (T := b.unop) z₁) = p₂.app b (pt P (T := b.unop) z₂) :=
            hom_eq (yoneda.obj W) k.fst
          let c₁ := (R.equiv b).obj (mk (p₁.app b (pt P (T := b.unop) z₁)))
          let c₂ := (R.equiv b).obj (mk (p₁.app b (pt P (T := b.unop) z₂)))
          have hc_fst : pt (yoneda.obj A.U) c₁.fst = pt (yoneda.obj A.U) c₂.fst := by
            change R.toSource.app b (p₁.app b (pt P (T := b.unop) z₁)) =
              R.toSource.app b (p₁.app b (pt P (T := b.unop) z₂))
            rw [hcond, hcond, h2]
          let k' : c₁ ⟶ c₂ :=
            { fst := homOfEq (yoneda.obj A.U) hc_fst
              snd := k.snd
              w := by
                have kw : (A.map.app ⟨b⟩).toFunctor.map ((st.app ⟨b⟩).toFunctor.map k.fst) ≫
                    ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b (pt P (T := b.unop) z₂))).hom ≫
                      c₂.iso.hom) =
                  ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b (pt P (T := b.unop) z₁))).hom ≫
                    c₁.iso.hom) ≫ (q.app ⟨b⟩).toFunctor.map k.snd := k.w
                have hcomp_eq : (eqToIso (efst b (pt P (T := b.unop) z₁))).hom ≫
                    homOfEq (yoneda.obj A.U) hc_fst =
                  (st.app ⟨b⟩).toFunctor.map k.fst ≫ (eqToIso (efst b (pt P (T := b.unop) z₂))).hom :=
                  subU _ _
                have h1 := congrArg (A.map.app ⟨b⟩).toFunctor.map hcomp_eq
                erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h1
                let he1 := ((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (efst b (pt P (T := b.unop) z₁))))
                calc (A.map.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj A.U) hc_fst) ≫ c₂.iso.hom
                    = he1.inv ≫ (he1.hom ≫ (A.map.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj A.U) hc_fst)) ≫
                      c₂.iso.hom := by simp [he1, Category.assoc]
                  _ = he1.inv ≫ ((A.map.app ⟨b⟩).toFunctor.map ((st.app ⟨b⟩).toFunctor.map k.fst) ≫
                      ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b (pt P (T := b.unop) z₂))).hom ≫
                        c₂.iso.hom)) := by
                          change he1.inv ≫ (((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b (pt P (T := b.unop) z₁))).hom ≫
                            (A.map.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj A.U) hc_fst)) ≫ c₂.iso.hom) = _
                          rw [h1, Category.assoc]
                  _ = he1.inv ≫ (he1.hom ≫ c₁.iso.hom) ≫ (q.app ⟨b⟩).toFunctor.map k.snd := by
                          rw [kw]; rfl
                  _ = c₁.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map k.snd := by simp [he1, Category.assoc] }
          have h1 : p₁.app b (pt P (T := b.unop) z₁) = p₁.app b (pt P (T := b.unop) z₂) :=
            hom_eq R.space ((R.equiv b).preimage k')
          have hz_pt : pt P (T := b.unop) z₁ = pt P (T := b.unop) z₂ := hpb.2.1 _ _ ⟨h1, h2⟩
          have hz : z₁ = z₂ := pt_injective (P := P) hz_pt
          subst hz
          exact ⟨𝟙 z₁, CategoricalPullback.hom_ext (subW _ _) (subT _ _)⟩
        · let d₀ : CategoricalPullback (A.map.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
            ⟨(st.app ⟨b⟩).toFunctor.obj d.fst, d.snd, d.iso⟩
          let rObj := (R.equiv b).asEquivalence.inverse.obj d₀
          let r : R.space.obj b := pt R.space rObj
          let rc := (R.equiv b).asEquivalence.counitIso.app d₀
          have hr_fst : R.toSource.app b r = pt (yoneda.obj W) d.fst ≫ ι :=
            hom_eq (yoneda.obj A.U) rc.hom.fst
          obtain ⟨z, hz₁, hz₂⟩ := hpb.2.2 r (pt (yoneda.obj W) d.fst) hr_fst
          have hz1_obj : mk (p₁.app b z) = rObj :=
            pt_injective (P := R.space) (T := b.unop) hz₁
          have hz1_eq : (R.equiv b).obj (mk (p₁.app b z)) = (R.equiv b).obj rObj :=
            congrArg (R.equiv b).obj hz1_obj
          let hsnd_iso : ((E b).obj (mk z)).snd ≅ d.snd :=
            eqToIso (show ((E b).obj (mk z)).snd = ((R.equiv b).obj rObj).snd from
              congrArg CategoricalPullback.snd hz1_eq) ≪≫
            (⟨rc.hom.snd, rc.inv.snd, subT _ _, subT _ _⟩ : ((R.equiv b).obj rObj).snd ≅ d.snd)
          let hfst_m : (mk (p₂.app b z) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj (.mk (op b.unop))) ⟶
              d.fst := homOfEq (yoneda.obj W) (T := b.unop) hz₂
          let hfst_inv : d.fst ⟶
              (mk (p₂.app b z) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj (.mk (op b.unop))) :=
            homOfEq (yoneda.obj W) (T := b.unop) hz₂.symm
          have hrc_w' : ∀ (xObj : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) (hx : xObj = rObj),
              (A.map.app ⟨b⟩).toFunctor.map (eqToIso (congrArg (fun t => ((R.equiv b).obj t).fst) hx)).hom ≫
                (A.map.app ⟨b⟩).toFunctor.map rc.hom.fst ≫ d.iso.hom =
              ((R.equiv b).obj xObj).iso.hom ≫
                (q.app ⟨b⟩).toFunctor.map (eqToIso (congrArg (fun t => ((R.equiv b).obj t).snd) hx)).hom ≫
                (q.app ⟨b⟩).toFunctor.map rc.hom.snd := by
            rintro _ rfl
            simp only [eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
            exact rc.hom.w
          refine ⟨mk z, ⟨CategoricalPullback.mkIso
            ⟨hfst_m, hfst_inv, subW _ _, subW _ _⟩
            hsnd_iso ?_⟩⟩
          dsimp [E, hsnd_iso]
          have hcomp_eq : (st.app ⟨b⟩).toFunctor.map hfst_m =
              (eqToIso (efst b z)).hom ≫
                (eqToIso (congrArg (fun t => ((R.equiv b).obj t).fst) hz1_obj)).hom ≫ rc.hom.fst := subU _ _
          change (A.map.app ⟨b⟩).toFunctor.map ((st.app ⟨b⟩).toFunctor.map hfst_m) ≫
              d.iso.hom =
            ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b z)).hom ≫
              ((R.equiv b).obj (mk (p₁.app b z))).iso.hom) ≫
            (q.app ⟨b⟩).toFunctor.map
              ((eqToIso (congrArg (fun t => ((R.equiv b).obj t).snd) hz1_obj)).hom ≫ rc.hom.snd)
          erw [hcomp_eq, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
            CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
          congr 1
          exact hrc_w' (mk (p₁.app b z)) hz1_obj
      have hEnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).map u.toLoc).toFunctor ⋙ E b' ≅
            E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} map' q u := by
        intro b b' u
        have subW : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj (.mk (op b'.unop))} (k₁ k₂ : M ⟶ N),
            k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
        have subT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op b'.unop))} (k₁ k₂ : M ⟶ N),
            k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
        have subU : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A.U)).obj (.mk (op b'.unop))} (k₁ k₂ : M ⟶ N),
            k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
        refine NatIso.ofComponents (fun z => ?_) (fun {z₁ z₂} k =>
          CategoricalPullback.hom_ext (subW _ _) (subT _ _))
        let pz := pt P (T := b.unop) z
        have h1 : p₁.app b' (P.map u pz) = R.space.map u (p₁.app b pz) :=
          NatTrans.naturality_apply p₁ u pz
        have h2 : p₂.app b' (P.map u pz) = u.unop ≫ p₂.app b pz :=
          NatTrans.naturality_apply p₂ u pz
        let rn := (R.naturality u).app (mk (p₁.app b pz))
        let hfst_iso : mk (p₂.app b' (P.map u pz)) ≅
            ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).map u.toLoc).toFunctor.obj (mk (p₂.app b pz)) :=
          ⟨homOfEq (yoneda.obj W) h2, homOfEq (yoneda.obj W) h2.symm, subW _ _, subW _ _⟩
        let hsnd_iso : ((R.equiv b').obj (mk (p₁.app b' (P.map u pz)))).snd ≅
            ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.obj
              (((R.equiv b).obj (mk (p₁.app b pz))).snd) :=
          eqToIso (congrArg (fun r => ((R.equiv b').obj (mk r)).snd) h1) ≪≫
            ⟨rn.hom.snd, rn.inv.snd, subT _ _, subT _ _⟩
        refine CategoricalPullback.mkIso hfst_iso hsnd_iso ?_
        have hrn_w := rn.hom.w
        change (A.map.app ⟨b'⟩).toFunctor.map (rn.hom.fst) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map q u).obj ((R.equiv b).obj (mk (p₁.app b pz)))).iso.hom =
          ((R.equiv b').obj (mk (R.space.map u (p₁.app b pz)))).iso.hom ≫
            (q.app ⟨b'⟩).toFunctor.map rn.hom.snd at hrn_w
        have htwoMap' : ∀ (x : CategoricalPullback (map'.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor),
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} map' q u).obj x).iso.hom =
              (map'.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                (X₀.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
                (q.naturality u.toLoc).inv.toNatTrans.app x.snd := by
          intro x; rfl
        have htwoA : ∀ (x : CategoricalPullback (A.map.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor),
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map q u).obj x).iso.hom =
              (A.map.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                (X₀.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
                (q.naturality u.toLoc).inv.toNatTrans.app x.snd := by
          intro x; rfl
        have hnat_comp := Pseudofunctor.StrongTrans.comp_naturality_hom_app st A.map u.toLoc (mk (p₂.app b pz))
        change (map'.app ⟨b'⟩).toFunctor.map hfst_iso.hom ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} map' q u).obj ((E b).obj z)).iso.hom =
          ((E b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).map u.toLoc).toFunctor.obj z)).iso.hom ≫
            (q.app ⟨b'⟩).toFunctor.map hsnd_iso.hom
        rw [htwoMap']
        dsimp only [E]
        have hnat_comp' : (map'.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b (pt P (T := b.unop) z))) =
            (A.map.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz))) ≫
              (A.map.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b pz))) :=
          hnat_comp
        rw [hnat_comp']
        have hA_nat := (Cat.Hom.toNatIso (A.map.naturality u.toLoc)).hom.naturality (eqToIso (efst b pz)).hom
        have hA_nat' : (A.map.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b pz))) ≫
            (X₀.toSchPseudofunctor.map u.toLoc).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b pz)).hom) =
          (A.map.app ⟨b'⟩).toFunctor.map (((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map
            (eqToIso (efst b pz)).hom) ≫
            (A.map.naturality u.toLoc).hom.toNatTrans.app ((R.equiv b).obj (mk (p₁.app b pz))).fst := hA_nat.symm
        change (A.map.app ⟨b'⟩).toFunctor.map ((st.app ⟨b'⟩).toFunctor.map hfst_iso.hom) ≫
            ((A.map.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz))) ≫
              (A.map.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b pz)))) ≫
            (X₀.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b pz)).hom ≫
                ((R.equiv b).obj (mk (p₁.app b pz))).iso.hom) ≫
            (q.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj (mk (p₁.app b pz))).snd =
          ((A.map.app ⟨b'⟩).toFunctor.map (eqToIso (efst b' (P.map u pz))).hom ≫
              ((R.equiv b').obj (mk (p₁.app b' (P.map u pz)))).iso.hom) ≫
            (q.app ⟨b'⟩).toFunctor.map hsnd_iso.hom
        rw [CategoryTheory.Functor.map_comp]
        have hmorU : (st.app ⟨b'⟩).toFunctor.map hfst_iso.hom ≫
              (st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz)) ≫
              ((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToIso (efst b pz)).hom =
            (eqToIso (efst b' (P.map u pz))).hom ≫
              (eqToIso (congrArg (fun r => ((R.equiv b').obj (mk r)).fst) h1)).hom ≫ rn.hom.fst :=
          subU _ _
        have hstep1 : (A.map.app ⟨b'⟩).toFunctor.map ((st.app ⟨b'⟩).toFunctor.map hfst_iso.hom) ≫
              ((A.map.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz))) ≫
                (A.map.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b pz)))) ≫
              ((X₀.toSchPseudofunctor.map u.toLoc).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b pz)).hom) ≫
                (X₀.toSchPseudofunctor.map u.toLoc).toFunctor.map ((R.equiv b).obj (mk (p₁.app b pz))).iso.hom) ≫
              (q.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj (mk (p₁.app b pz))).snd =
            (A.map.app ⟨b'⟩).toFunctor.map ((st.app ⟨b'⟩).toFunctor.map hfst_iso.hom ≫
                (st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz)) ≫
                ((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToIso (efst b pz)).hom) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map q u).obj ((R.equiv b).obj (mk (p₁.app b pz)))).iso.hom := by
          rw [htwoA]
          have hm1 := (A.map.app ⟨b'⟩).toFunctor.map_comp
            ((st.app ⟨b'⟩).toFunctor.map hfst_iso.hom)
            ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz)) ≫
              ((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToIso (efst b pz)).hom)
          have hm2 := (A.map.app ⟨b'⟩).toFunctor.map_comp
            ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz)))
            (((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToIso (efst b pz)).hom)
          erw [hm1, hm2]
          simp only [Category.assoc]
          rw [reassoc_of% hA_nat']
        refine hstep1.trans ?_
        rw [hmorU]
        have hm3 := (A.map.app ⟨b'⟩).toFunctor.map_comp
          (eqToIso (efst b' (P.map u pz))).hom
          ((eqToIso (congrArg (fun r => ((R.equiv b').obj (mk r)).fst) h1)).hom ≫ rn.hom.fst)
        have hm4 := (A.map.app ⟨b'⟩).toFunctor.map_comp
          (eqToIso (congrArg (fun r => ((R.equiv b').obj (mk r)).fst) h1)).hom
          rn.hom.fst
        erw [hm3, hm4, Category.assoc, Category.assoc, hrn_w]
        have hlast : ∀ (r : R.space.obj b') (hr : r = R.space.map u (p₁.app b pz)),
            (A.map.app ⟨b'⟩).toFunctor.map (eqToIso (congrArg (fun x => ((R.equiv b').obj (mk x)).fst) hr)).hom ≫
              (((R.equiv b').obj (mk (R.space.map u (p₁.app b pz)))).iso.hom ≫
                (q.app ⟨b'⟩).toFunctor.map rn.hom.snd) =
            ((R.equiv b').obj (mk r)).iso.hom ≫
              (q.app ⟨b'⟩).toFunctor.map
                ((eqToIso (congrArg (fun x => ((R.equiv b').obj (mk x)).snd) hr)).hom ≫ rn.hom.snd) := by
          rintro _ rfl
          simp only [eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id]
          erw [Category.id_comp, Category.id_comp]
        rw [Category.assoc]
        exact congrArg _ (hlast (p₁.app b' (P.map u pz)) h1)
      let R' : SpaceRep map' q :=
        { space := P
          isAlgebraicSpace := hP
          equiv := E
          isEquivalence := hEequiv
          naturality := hEnat }
      have hR'_toBase : R'.toBase = p₁ ≫ R.toBase := by
        ext b z; rfl
      -- Build the étale presentation of `P` by pulling back `π.a` along `p₁ : P ⟶ R.space`.
      let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
      let h : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
      have hg_eq : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
      have hh_eq : yoneda.map h = π.a ≫ R.toSource := yoneda.map_preimage _
      let e₁ : yoneda.obj (pullback h ι) ≅ pullback (yoneda.map h) (yoneda.map ι) :=
        PreservesPullback.iso yoneda h ι
      let e₂ : pullback (π.a ≫ R.toSource) (yoneda.map ι) ≅ pullback π.a p₁ :=
        (pullbackRightPullbackFstIso R.toSource (yoneda.map ι) π.a).symm
      let e : yoneda.obj (pullback h ι) ≅ pullback π.a p₁ :=
        e₁ ≪≫ pullback.congrHom hh_eq rfl ≪≫ e₂
      let p' : yoneda.obj (pullback h ι) ⟶ P := e.hom ≫ pullback.snd π.a p₁
      let u' : yoneda.obj (pullback h ι) ⟶ yoneda.obj π.U := e.hom ≫ pullback.fst π.a p₁
      have hpull : IsPullback u' p' π.a p₁ :=
        IsPullback.of_iso_pullback
          ⟨by simpa [u', p', Category.assoc] using (pullback.condition (f := π.a) (g := p₁))⟩
          e rfl rfl
      have hpEtale : MorphismProperty.presheaf @Etale p' :=
        (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
          hpull π.isEtaleAtlas.etale
      have hpSurj : MorphismProperty.presheaf @Surjective p' :=
        (MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective) (F := yoneda)).of_isPullback
          hpull π.isEtaleAtlas.surjective
      let π' : EtalePresentation P := ⟨pullback h ι, p', ⟨hpEtale, hpSurj⟩⟩
      have hu'_eq : u' = yoneda.map (pullback.fst h ι) := by
        have he2_fst : e₂.hom ≫ pullback.fst π.a p₁ =
            pullback.fst (π.a ≫ R.toSource) (yoneda.map ι) :=
          pullbackRightPullbackFstIso_inv_fst R.toSource (yoneda.map ι) π.a
        calc u' = e₁.hom ≫ (pullback.congrHom hh_eq rfl).hom ≫
              (e₂.hom ≫ pullback.fst π.a p₁) := by simp [u', e, Category.assoc]
          _ = e₁.hom ≫ (pullback.congrHom hh_eq rfl).hom ≫
              pullback.fst (π.a ≫ R.toSource) (yoneda.map ι) := by rw [he2_fst]
          _ = e₁.hom ≫ pullback.fst (yoneda.map h) (yoneda.map ι) := by
                simp [pullback.congrHom, pullback.map]
          _ = yoneda.map (pullback.fst h ι) := PreservesPullback.iso_hom_fst yoneda h ι
      have hcomp_base : π'.a ≫ R'.toBase = yoneda.map (pullback.fst h ι ≫ g) := by
        calc π'.a ≫ R'.toBase = (p' ≫ p₁) ≫ R.toBase := by rw [hR'_toBase, ← Category.assoc]
          _ = (u' ≫ π.a) ≫ R.toBase := by rw [hpull.w]
          _ = yoneda.map (pullback.fst h ι) ≫ (π.a ≫ R.toBase) := by rw [hu'_eq, Category.assoc]
          _ = yoneda.map (pullback.fst h ι ≫ g) := by rw [← hg_eq, Functor.map_comp]
      have hpre_eq : yoneda.preimage (π'.a ≫ R'.toBase) = pullback.fst h ι ≫ g := by
        rw [hcomp_base, yoneda.preimage_map]
      refine ⟨R', ⟨π', ?_⟩, ⟨π', ?_⟩⟩
      · rw [hpre_eq]
        have : Smooth g := hsm
        have : Etale ι := hιEtale
        have : Etale (pullback.fst h ι) := inferInstance
        infer_instance
      · rw [hpre_eq]
        refine ⟨fun y => ?_⟩
        have hy_mem : StackPoints.ofScheme q y ∈ ⋃ V ∈ t, f '' (V.1 : Set A.U) :=
          ht (Set.mem_univ _)
        rcases Set.mem_iUnion.1 hy_mem with ⟨V, hV⟩
        rcases Set.mem_iUnion.1 hV with ⟨hVt, u, huV, huEq⟩
        obtain ⟨L, hL, i, j, ⟨eIso⟩⟩ := hquot_exact huEq.symm
        let fi : L ⟶ T := i ≫ T.fromSpecResidueField y
        let fj : L ⟶ A.U := j ≫ A.U.fromSpecResidueField u
        have eIso' : (A.map.app (.mk (op L))).toFunctor.obj ⟨⟨fj⟩⟩ ≅
            (q.app (.mk (op L))).toFunctor.obj ⟨⟨fi⟩⟩ :=
          (hschemeNat A.map fj).symm ≪≫
            (hpullIso j (A.U.fromSpecResidueField u) _).symm ≪≫
            eIso.symm ≪≫
            hpullIso i (T.fromSpecResidueField y) _ ≪≫
            hschemeNat q fi
        let c : CategoricalPullback (A.map.app (.mk (op L))).toFunctor
            (q.app (.mk (op L))).toFunctor :=
          ⟨(show ULift.{u + 1} (Discrete (L ⟶ A.U)) from ⟨⟨fj⟩⟩),
           (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨fi⟩⟩), eIso'⟩
        have : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
        let rObj := (R.equiv (op L)).asEquivalence.inverse.obj c
        let r : R.space.obj (op L) := pt R.space rObj
        let rc := (R.equiv (op L)).asEquivalence.counitIso.app c
        have hr_fst : R.toSource.app (op L) r = fj := hom_eq (yoneda.obj A.U) rc.hom.fst
        have hr_snd : R.toBase.app (op L) r = fi := hom_eq (yoneda.obj T) rc.hom.snd
        obtain ⟨Z, zL, zU, hpbZ⟩ := π.isEtaleAtlas.etale.1 (yonedaEquiv.symm r)
        have hzSurj : Surjective zL := π.isEtaleAtlas.surjective.2 (yonedaEquiv.symm r) zU zL hpbZ
        obtain ⟨l₀⟩ := (hfield hL).2
        obtain ⟨z₀, -⟩ := hzSurj.1 l₀
        let uZ : Z ⟶ π.U := yoneda.preimage zU
        have huZ_eq : yoneda.map uZ = zU := yoneda.map_preimage _
        have hcondU : uZ ≫ h = zL ≫ fj := by
          apply Functor.map_injective yoneda
          calc yoneda.map (uZ ≫ h) = (zU ≫ π.a) ≫ R.toSource := by
                rw [Functor.map_comp, huZ_eq, hh_eq, Category.assoc]
            _ = yoneda.map zL ≫ (yonedaEquiv.symm r ≫ R.toSource) := by rw [hpbZ.w, Category.assoc]
            _ = yoneda.map (zL ≫ fj) := by
                rw [Functor.map_comp]; congr 1
                apply yonedaEquiv.injective
                simpa [yonedaEquiv_comp, yonedaEquiv] using hr_fst
        have hcondT : uZ ≫ g = zL ≫ fi := by
          apply Functor.map_injective yoneda
          calc yoneda.map (uZ ≫ g) = (zU ≫ π.a) ≫ R.toBase := by
                rw [Functor.map_comp, huZ_eq, hg_eq, Category.assoc]
            _ = yoneda.map zL ≫ (yonedaEquiv.symm r ≫ R.toBase) := by rw [hpbZ.w, Category.assoc]
            _ = yoneda.map (zL ≫ fi) := by
                rw [Functor.map_comp]; congr 1
                apply yonedaEquiv.injective
                simpa [yonedaEquiv_comp, yonedaEquiv] using hr_snd
        have hw_h : h (uZ z₀) = u := by
          rw [← Scheme.Hom.comp_apply, hcondU, Scheme.Hom.comp_apply]
          change (j ≫ A.U.fromSpecResidueField u) (zL z₀) = u
          rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        have hw_g : g (uZ z₀) = y := by
          rw [← Scheme.Hom.comp_apply, hcondT, Scheme.Hom.comp_apply]
          change (i ≫ T.fromSpecResidueField y) (zL z₀) = y
          rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        let iV : J := ⟨V, hVt⟩
        have hVrange : u ∈ Set.range iV.1.1.ι := by
          rw [Scheme.Opens.range_ι]
          exact huV
        obtain ⟨vV, hvV⟩ := hVrange
        have hcompV : Wcover.f iV ≫ ι = iV.1.1.ι := by
          simp [ι, Wcover, AlgebraicGeometry.sigmaOpenCover, W, g]
        have hmem_ι : ∃ w : W, ι w = h (uZ z₀) := by
          rw [hw_h]
          refine ⟨Wcover.f iV vV, ?_⟩
          change (Wcover.f iV ≫ ι) vV = u
          rw [hcompV]
          exact hvV
        obtain ⟨w, hw⟩ := hmem_ι
        obtain ⟨v, hv, -⟩ := Scheme.Pullback.exists_preimage_pullback
          (f := h) (g := ι) (uZ z₀) w hw.symm
        exact ⟨v, by rw [Scheme.Hom.comp_apply, hv, hw_g]⟩
    let A' : SmoothAtlas X₀.toSchPseudofunctor :=
      { U := W
        map := map'
        isSmooth := ⟨fun T => isGroupoid (yoneda.obj W) T, X₀.isGroupoid,
          fun T q => let ⟨R', hS, _⟩ := hrep T q; ⟨R', hS⟩⟩
        isSurjective := ⟨fun T => isGroupoid (yoneda.obj W) T, X₀.isGroupoid,
          fun T q => let ⟨R', _, hSu⟩ := hrep T q; ⟨R', hSu⟩⟩ }
    exact ⟨A', hWcompact, hWqs⟩
  exact hCompactAtlas

end HodgeAtoms.Stack
