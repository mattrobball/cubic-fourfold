module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras
import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismAlgebraicSpaceUnconditional
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartComposition
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation.LimitPreservingIff
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.EnlargementAboveCardinal
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import Mathlib.RingTheory.FiniteType
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# One-sided detection of isomorphisms from a small site, locally finitely presented case

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport`: a morphism
between TauCeti algebraic spaces over `T₀`, from a space with a locally finitely presented
presentation in the small site `B₀`, inducing a bijection on `B₀`-restrictions, is an
isomorphism on all schemes provided the target restricts algebraically and locally finitely
presented on every enlargement of `B₀` containing a presentation scheme of the target (the
enlargement in the proof is chosen above both the test scheme and that presentation scheme).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- One-sided strengthening of lfp restriction-detection of isomorphisms: only the source
needs a presentation in `B₀`; for the target, algebraicity and local finite presentation are
needed only on enlargements containing a chosen (arbitrary) presentation scheme of the
target. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_isomorphism_lfp_restriction"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_isomorphismLfpRestriction
    (T₀ : Scheme.{u}) (X P : SchemePresheaf.{u})
    (p : X ⟶ yoneda.obj T₀) (q : P ⟶ yoneda.obj T₀)
    (hX : Spaces.IsAlgebraicSpace X) (hP : Spaces.IsAlgebraicSpace P)
    (π : EtalePresentation X) (hlfp : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ p)))
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT₀ : B₀.Contains T₀) (hπ : B₀.Contains π.U)
    (πP : EtalePresentation P)
    (Φ : X ⟶ P) (hΦ : Φ ≫ q = p)
    (hB₀_bij : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B₀ T₀ hT₀,
      Function.Bijective (fun s : (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor.obj (op W) =>
        (⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W)) s.1, by
          rw [StacksBridge.mem_spaceRestriction_iff]
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦ (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W))) s.1
          exact h1.trans ((StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W) s.1).1 s.2)⟩ :
          (StacksBridge.spaceRestriction B₀ T₀ hT₀ P q).toFunctor.obj (op W))))
    (hP_site : ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT : B.Contains T₀),
      Stacks.AlgebraicGeometry.IsContained (τ := .fppf) B₀ B → B.Contains πP.U →
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT
        (StacksBridge.spaceRestriction B T₀ hT P q).toFunctor ∧
      Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT (StacksBridge.spaceRestriction B T₀ hT P q).toFunctor)) :
    IsIso Φ := by
  classical
  have hΦ_app : ∀ (V : Scheme.{u}) (s : X.obj (op V)),
      q.app (op V) (Φ.app (op V) s) = p.app (op V) s := fun V s =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op V)) s
  -- Step 1: bijectivity on fibres over `f : Spec R ⟶ Spec A ⊆ T₀`.
  have hAff : ∀ (U : T₀.affineOpens) (V : Scheme.{u}) [IsAffine V]
      (fU : V ⟶ (U.1 : Scheme.{u})),
      Function.Bijective (fun s : { s : X.obj (op V) // p.app (op V) s = fU ≫ U.1.ι } =>
        (⟨Φ.app (op V) s.1, (hΦ_app V s.1).trans s.2⟩ :
          { t : P.obj (op V) // q.app (op V) t = fU ≫ U.1.ι })) := by
    intro U V _ fU
    have : IsAffine (U.1 : Scheme.{u}) := U.2
    let eU : (U.1 : Scheme.{u}) ≅ Spec Γ((U.1 : Scheme.{u}), ⊤) := (U.1 : Scheme.{u}).isoSpec
    let eV : V ≅ Spec Γ(V, ⊤) := V.isoSpec
    let RA : Type u := Γ((U.1 : Scheme.{u}), ⊤)
    let RV : Type u := Γ(V, ⊤)
    let : Algebra RA RV := fU.appTop.hom.toAlgebra
    let uT : Spec (.of RA) ⟶ T₀ := eU.inv ≫ U.1.ι
    let fSpec : Spec (.of RV) ⟶ Spec (.of RA) :=
      Spec.map (CommRingCat.ofHom (algebraMap RA RV))
    have hnat : eV.hom ≫ fSpec = fU ≫ eU.hom := Scheme.isoSpec_hom_naturality fU
    have hcomp : eV.hom ≫ fSpec ≫ uT = fU ≫ U.1.ι := by
      rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id_assoc]
    have hU_B₀ : B₀.Contains (U.1 : Scheme.{u}) := Stacks.AlgebraicGeometry.BigFppfSite.contains_coe_opens B₀ hT₀ U.1
    have hRA_B₀ : B₀.Contains (Spec (.of RA)) := Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B₀ eU.inv hU_B₀
    have hR₀_B₀ : ∀ R₀ : { B : Subalgebra RA RV // B.FG }, B₀.Contains (Spec (.of R₀.1)) := by
      intro R₀
      have : Algebra.FiniteType RA R₀.1 := (Subalgebra.fg_iff_finiteType R₀.1).1 R₀.2
      exact Stacks.AlgebraicGeometry.Scheme.size_Spec_lt_of_finiteType B₀.aleph0_lt_cutoff B₀.cutoff_isStrongPrelimit
        RA R₀.1 hRA_B₀
    obtain ⟨B', hcont, hμ⟩ :=
      Stacks.AlgebraicGeometry.BigFppfSite.exists_isContained_lt_cutoff B₀ (max (Stacks.AlgebraicGeometry.Scheme.size (Spec (.of RV))) (Stacks.AlgebraicGeometry.Scheme.size πP.U))
    have hRV_B' : B'.Contains (Spec (.of RV)) := lt_of_le_of_lt (le_max_left _ _) hμ
    have hπP_B' : B'.Contains πP.U := lt_of_le_of_lt (le_max_right _ _) hμ
    have hT' : B'.Contains T₀ := hcont.1 T₀ hT₀
    have hπ' : B'.Contains π.U := hcont.1 π.U hπ
    have hRA_B' : B'.Contains (Spec (.of RA)) := hcont.1 _ hRA_B₀
    have hR₀_B' : ∀ R₀ : { B : Subalgebra RA RV // B.FG }, B'.Contains (Spec (.of R₀.1)) :=
      fun R₀ => hcont.1 _ (hR₀_B₀ R₀)
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B' T₀ hT' := Over.mk (𝟙 (B'.obj hT'))
    have htermObj : Limits.IsTerminal termObj := Over.mkIdTerminal (X := B'.obj hT')
    have hterm : Limits.IsTerminal (yoneda.obj termObj) :=
      htermObj.isTerminalObj yoneda _
    let GX := (StacksBridge.spaceRestriction B' T₀ hT' X p).toFunctor
    let GP := (StacksBridge.spaceRestriction B' T₀ hT' P q).toFunctor
    have hGX_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B' T₀ hT' GX :=
      StacksBridge.isAlgebraicSpace_spaceRestriction B' T₀ hT' X hX p π hπ'
    have hGX_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' T₀ hT' (Stacks.AlgebraicGeometry.Space.toYonedaId B' T₀ hT' GX) := by
      have hresp : MorphismProperty.RespectsIso
          (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u}) :=
        MorphismProperty.IsStableUnderBaseChange.respectsIso
      have hpre : yoneda.preimage (π.a ≫ p) = yonedaEquiv (π.a ≫ p) := by
        rw [← yonedaEquiv_yoneda_map (yoneda.preimage (π.a ≫ p)), Functor.map_preimage]
      obtain ⟨V, x, e, he, key⟩ := StacksBridge.exists_chart_spaceRestriction B' T₀ hT' X p π hπ'
      have haEtale := key _ π.isEtaleAtlas.etale
      have haSurj := key _ π.isEtaleAtlas.surjective
      let termObj' : Stacks.AlgebraicGeometry.BigFppfOver B' T₀ hT' := Over.mk (𝟙 (B'.obj hT'))
      have hbEtale := Stacks.AlgebraicGeometry.Space.presheaf_etale_id B' T₀ hT' termObj'
      let hV : V ⟶ termObj' := Over.homMk V.hom (by simp [termObj'])
      have hterm' : Limits.IsTerminal (yoneda.obj termObj') :=
        (Over.mkIdTerminal (X := B'.obj hT')).isTerminalObj yoneda _
      have hcomm : yoneda.map hV ≫ 𝟙 (yoneda.obj termObj') =
          yonedaEquiv.symm x ≫
            Stacks.AlgebraicGeometry.Space.toYonedaId B' T₀ hT' (StacksBridge.spaceRestriction B' T₀ hT' X p).toFunctor :=
        hterm'.hom_ext _ _
      have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T₀ hT').map hV = B'.inclusion.map V.hom := rfl
      have hlocmap : LocallyOfFinitePresentation ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T₀ hT').map hV) ↔
          LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ p)) := by
        rw [hmap, ← he, hpre]
        exact MorphismProperty.cancel_left_of_respectsIso _ e.hom _
      refine (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B' T₀ hT'
        (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
        Stacks.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget hGX_alg
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B' T₀ hT' termObj) _).mpr ?_
      exact ⟨V, termObj', yonedaEquiv.symm x, 𝟙 (yoneda.obj termObj'), hV, haEtale, hbEtale,
        haSurj, hcomm, hlocmap.2 hlfp⟩
    obtain ⟨hGP_alg, hGP_lfp⟩ := hP_site B' hT' hcont hπP_B'
    have hGX_rlp : Stacks.AlgebraicGeometry.RelativelyLimitPreserving.{u, u, u, u} B' T₀ hT' (Stacks.AlgebraicGeometry.Space.toYonedaId B' T₀ hT' GX) :=
      (Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_iff_relativelyLimitPreserving B' T₀ hT'
        hGX_alg (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B' T₀ hT' termObj) _).1 hGX_lfp
    have hGP_rlp : Stacks.AlgebraicGeometry.RelativelyLimitPreserving.{u, u, u, u} B' T₀ hT' (Stacks.AlgebraicGeometry.Space.toYonedaId B' T₀ hT' GP) :=
      (Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_iff_relativelyLimitPreserving B' T₀ hT'
        hGP_alg (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B' T₀ hT' termObj) _).1 hGP_lfp
    let X_base : Stacks.AlgebraicGeometry.BigFppfOver B' T₀ hT' := Stacks.AlgebraicGeometry.siteObject B' T₀ hT' hRA_B' uT
    let y_base : (yoneda.obj termObj).obj (op X_base) :=
      Over.homMk X_base.hom (by simp [termObj])
    have : IsDirectedOrder { B : Subalgebra RA RV // B.FG } :=
      ⟨fun B C => ⟨⟨B.1 ⊔ C.1, Subalgebra.FG.sup B.2 C.2⟩,
        (le_sup_left : B.1 ≤ B.1 ⊔ C.1), (le_sup_right : C.1 ≤ B.1 ⊔ C.1)⟩⟩
    have : Nonempty { B : Subalgebra RA RV // B.FG } := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
    let J := { B : Subalgebra RA RV // B.FG }ᵒᵖ
    let I := ULiftHom.{u} J
    have : IsCofiltered I := IsCofiltered.of_equivalence (ULiftHom.equiv (C := J))
    let objOf (R₀ : { B : Subalgebra RA RV // B.FG }) : Over X_base :=
      let W : Stacks.AlgebraicGeometry.BigFppfOver B' T₀ hT' :=
        Stacks.AlgebraicGeometry.siteObject B' T₀ hT' (hR₀_B' R₀) (Spec.map (CommRingCat.ofHom (algebraMap RA R₀.1)) ≫ uT)
      Over.mk (Over.homMk (ObjectProperty.homMk
        (Spec.map (CommRingCat.ofHom (algebraMap RA R₀.1))))
        (by apply B'.inclusion.map_injective; rfl) : W ⟶ X_base)
    let D : I ⥤ Over X_base :=
      { obj := fun i => objOf i.unop
        map := fun {i j} f =>
          Over.homMk (Over.homMk (ObjectProperty.homMk
            (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (leOfHom f.down.unop)).toRingHom)))
            (by
              apply B'.inclusion.map_injective
              show Spec.map _ ≫ Spec.map _ ≫ uT = Spec.map _ ≫ uT
              rw [← Category.assoc, ← Spec.map_comp]
              congr 2))
            (by
              apply Over.OverMorphism.ext
              apply B'.inclusion.map_injective
              show Spec.map _ ≫ Spec.map _ = Spec.map _
              rw [← Spec.map_comp]
              congr 1)
        map_id := fun i => by
          apply Over.OverMorphism.ext
          apply Over.OverMorphism.ext
          apply B'.inclusion.map_injective
          show Spec.map _ = 𝟙 _
          rw [← Spec.map_id]
          congr 1
        map_comp := fun f g => by
          apply Over.OverMorphism.ext
          apply Over.OverMorphism.ext
          apply B'.inclusion.map_injective
          show Spec.map _ = Spec.map _ ≫ Spec.map _
          rw [← Spec.map_comp]
          congr 1 }
    let ptObj : Over X_base :=
      let W : Stacks.AlgebraicGeometry.BigFppfOver B' T₀ hT' := Stacks.AlgebraicGeometry.siteObject B' T₀ hT' hRV_B' (fSpec ≫ uT)
      Over.mk (Over.homMk (ObjectProperty.homMk fSpec)
        (by apply B'.inclusion.map_injective; rfl) : W ⟶ X_base)
    let c : Limits.Cone D :=
      { pt := ptObj
        π :=
          { app := fun i =>
              Over.homMk (Over.homMk (ObjectProperty.homMk
                (Spec.map (CommRingCat.ofHom i.unop.1.val.toRingHom)))
                (by
                  apply B'.inclusion.map_injective
                  show Spec.map _ ≫ Spec.map _ ≫ uT = fSpec ≫ uT
                  rw [← Category.assoc, ← Spec.map_comp]
                  congr 2))
                (by
                  apply Over.OverMorphism.ext
                  apply B'.inclusion.map_injective
                  show Spec.map _ ≫ Spec.map _ = fSpec
                  rw [← Spec.map_comp]
                  congr 1)
            naturality := fun i j f => by
              apply Over.OverMorphism.ext
              apply Over.OverMorphism.ext
              apply B'.inclusion.map_injective
              show 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
              rw [Category.id_comp, ← Spec.map_comp]
              congr 1 } }
    let hc_lim : Limits.IsLimit ((Over.forget X_base ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T₀ hT').mapCone c) :=
      (spec_isLimit_fg_subalgebras RA RV).some.whiskerEquivalence (ULiftHom.equiv (C := J)).symm
    let hcX := (hGX_rlp X_base y_base I D c hc_lim
      (fun i => by change IsAffine (Spec (.of i.unop.1)); infer_instance)
      (by change IsAffine (Spec (.of RV)); infer_instance)).some
    let hcP := (hGP_rlp X_base y_base I D c hc_lim
      (fun i => by change IsAffine (Spec (.of i.unop.1)); infer_instance)
      (by change IsAffine (Spec (.of RV)); infer_instance)).some
    let FX := Stacks.AlgebraicGeometry.sectionFiber B' T₀ hT' (Stacks.AlgebraicGeometry.Space.toYonedaId B' T₀ hT' GX) X_base y_base
    let FP := Stacks.AlgebraicGeometry.sectionFiber B' T₀ hT' (Stacks.AlgebraicGeometry.Space.toYonedaId B' T₀ hT' GP) X_base y_base
    let η : FX ⟶ FP :=
      { app := fun Y => ↾fun s =>
          ⟨⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T₀ hT').obj Y.unop.left)) s.1.1, by
            rw [StacksBridge.mem_spaceRestriction_iff]
            exact (hΦ_app _ s.1.1).trans
              ((StacksBridge.mem_spaceRestriction_iff B' T₀ hT' X p _ s.1.1).1 s.1.2)⟩,
            htermObj.hom_ext _ _⟩
        naturality := fun Y₁ Y₂ g => by
          ext s
          apply Subtype.ext
          apply Subtype.ext
          exact Φ.naturality_apply _ s.1.1 }
    have hη_stage : ∀ i : I, IsIso (η.app (op (D.obj i))) := by
      intro i
      rw [CategoryTheory.isIso_iff_bijective]
      let W₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ T₀ hT₀ :=
        Stacks.AlgebraicGeometry.siteObject B₀ T₀ hT₀ (hR₀_B₀ i.unop)
          (Spec.map (CommRingCat.ofHom (algebraMap RA i.unop.1)) ≫ uT)
      have hbij := hB₀_bij W₀
      constructor
      · intro s₁ s₂ hs
        have h1 : (⟨s₁.1.1, (StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W₀) s₁.1.1).2
              ((StacksBridge.mem_spaceRestriction_iff B' T₀ hT' X p (op (D.obj i).left) s₁.1.1).1 s₁.1.2)⟩ :
            (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor.obj (op W₀)) =
          ⟨s₂.1.1, (StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W₀) s₂.1.1).2
              ((StacksBridge.mem_spaceRestriction_iff B' T₀ hT' X p (op (D.obj i).left) s₂.1.1).1 s₂.1.2)⟩ :=
          hbij.1 (Subtype.ext (congrArg (fun z => z.1.1) hs))
        exact Subtype.ext (Subtype.ext (congrArg (fun z :
          (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor.obj (op W₀) => z.1) h1))
      · intro t
        obtain ⟨s₀, hs₀⟩ := hbij.2
          ⟨t.1.1, (StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ P q (op W₀) t.1.1).2
            ((StacksBridge.mem_spaceRestriction_iff B' T₀ hT' P q (op (D.obj i).left) t.1.1).1 t.1.2)⟩
        refine ⟨⟨⟨s₀.1, (StacksBridge.mem_spaceRestriction_iff B' T₀ hT' X p (op (D.obj i).left) s₀.1).2
            ((StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W₀) s₀.1).1 s₀.2)⟩,
          htermObj.hom_ext _ _⟩, ?_⟩
        exact Subtype.ext (Subtype.ext (congrArg (fun z :
          (StacksBridge.spaceRestriction B₀ T₀ hT₀ P q).toFunctor.obj (op W₀) => z.1) hs₀))
    have hη_pt : IsIso (η.app (op c.pt)) := by
      let invCocone : Limits.Cocone (D.op ⋙ FP) :=
        { pt := FX.obj (op c.pt)
          ι :=
            { app := fun i =>
                have := hη_stage i.unop
                inv (η.app (op (D.obj i.unop))) ≫ FX.map (c.π.app i.unop).op
              naturality := fun i j f => by
                have := hη_stage i.unop
                have := hη_stage j.unop
                dsimp only [Functor.comp_map, Functor.const_obj_map]
                refine Eq.trans ?_ (Category.comp_id _).symm
                have hnat : inv (η.app (op (D.obj i.unop))) ≫ FX.map (D.map f.unop).op =
                    FP.map (D.map f.unop).op ≫ inv (η.app (op (D.obj j.unop))) := by
                  rw [IsIso.inv_comp_eq, ← Category.assoc, ← η.naturality, Category.assoc,
                    IsIso.hom_inv_id, Category.comp_id]
                show FP.map (D.map f.unop).op ≫ inv (η.app (op (D.obj j.unop))) ≫
                    FX.map (c.π.app j.unop).op = _
                rw [← Category.assoc, ← hnat, Category.assoc, ← FX.map_comp, ← op_comp, c.w f.unop] } }
      let inv_pt : FP.obj (op c.pt) ⟶ FX.obj (op c.pt) := hcP.desc invCocone
      refine ⟨⟨inv_pt, ?_, ?_⟩⟩
      · refine hcX.hom_ext fun i => ?_
        have := hη_stage i.unop
        change FX.map (c.π.app i.unop).op ≫ (η.app (op c.pt) ≫ inv_pt) =
          FX.map (c.π.app i.unop).op ≫ 𝟙 (FX.obj (op c.pt))
        refine Eq.trans ?_ (Category.comp_id _).symm
        rw [← Category.assoc, η.naturality, Category.assoc]
        have hfac : FP.map (c.π.app i.unop).op ≫ inv_pt = invCocone.ι.app i := hcP.fac invCocone i
        rw [hfac]
        dsimp only [invCocone]
        rw [IsIso.hom_inv_id_assoc]
      · refine hcP.hom_ext fun i => ?_
        have := hη_stage i.unop
        change FP.map (c.π.app i.unop).op ≫ (inv_pt ≫ η.app (op c.pt)) =
          FP.map (c.π.app i.unop).op ≫ 𝟙 (FP.obj (op c.pt))
        refine Eq.trans ?_ (Category.comp_id _).symm
        rw [← Category.assoc]
        have hfac : FP.map (c.π.app i.unop).op ≫ inv_pt = invCocone.ι.app i := hcP.fac invCocone i
        rw [hfac]
        dsimp only [invCocone]
        rw [Category.assoc, η.naturality, IsIso.inv_hom_id_assoc]
    have hSpec_bij : Function.Bijective
        (fun s : { s : X.obj (op (Spec (.of RV))) // p.app (op (Spec (.of RV))) s = fSpec ≫ uT } =>
          (⟨Φ.app (op (Spec (.of RV))) s.1, (hΦ_app _ s.1).trans s.2⟩ :
            { t : P.obj (op (Spec (.of RV))) // q.app (op (Spec (.of RV))) t = fSpec ≫ uT })) := by
      have hbij := (CategoryTheory.isIso_iff_bijective _).1 hη_pt
      constructor
      · intro s₁ s₂ hs
        let a₁ : FX.obj (op c.pt) :=
          ⟨⟨s₁.1, (StacksBridge.mem_spaceRestriction_iff B' T₀ hT' X p (op c.pt.left) s₁.1).2 s₁.2⟩,
            htermObj.hom_ext _ _⟩
        let a₂ : FX.obj (op c.pt) :=
          ⟨⟨s₂.1, (StacksBridge.mem_spaceRestriction_iff B' T₀ hT' X p (op c.pt.left) s₂.1).2 s₂.2⟩,
            htermObj.hom_ext _ _⟩
        have h1 : a₁ = a₂ := hbij.1 (Subtype.ext (Subtype.ext (congrArg
          (fun z : { t : P.obj (op (Spec (.of RV))) // q.app (op (Spec (.of RV))) t = fSpec ≫ uT } => z.1) hs)))
        exact Subtype.ext (congrArg (fun z => z.1.1) h1)
      · intro t
        let b : FP.obj (op c.pt) :=
          ⟨⟨t.1, (StacksBridge.mem_spaceRestriction_iff B' T₀ hT' P q (op c.pt.left) t.1).2 t.2⟩,
            htermObj.hom_ext _ _⟩
        obtain ⟨a, ha⟩ := hbij.2 b
        refine ⟨⟨a.1.1, (StacksBridge.mem_spaceRestriction_iff B' T₀ hT' X p (op c.pt.left) a.1.1).1 a.1.2⟩,
          Subtype.ext (congrArg (fun z => z.1.1) ha)⟩
    -- Transport bijectivity from `Spec (.of RV)` to `V` via `eV : V ≅ Spec (.of RV)`.
    constructor
    · intro s₁ s₂ hs
      have h1 : (⟨X.map eV.inv.op s₁.1, by
            rw [NatTrans.naturality_apply]
            change eV.inv ≫ p.app (op V) s₁.1 = fSpec ≫ uT
            rw [s₁.2, ← hcomp, Iso.inv_hom_id_assoc]⟩ :
          { s : X.obj (op (Spec (.of RV))) // p.app (op (Spec (.of RV))) s = fSpec ≫ uT }) =
        ⟨X.map eV.inv.op s₂.1, by
            rw [NatTrans.naturality_apply]
            change eV.inv ≫ p.app (op V) s₂.1 = fSpec ≫ uT
            rw [s₂.2, ← hcomp, Iso.inv_hom_id_assoc]⟩ := by
        apply hSpec_bij.1
        apply Subtype.ext
        show Φ.app _ (X.map eV.inv.op s₁.1) = Φ.app _ (X.map eV.inv.op s₂.1)
        have hval : Φ.app (op V) s₁.1 = Φ.app (op V) s₂.1 := congrArg Subtype.val hs
        rw [NatTrans.naturality_apply Φ, NatTrans.naturality_apply Φ, hval]
      have h2 := congrArg (fun z => X.map eV.hom.op z.1) h1
      dsimp only at h2
      rw [← types_comp_apply, ← X.map_comp, ← op_comp, eV.hom_inv_id, op_id, X.map_id,
        ← types_comp_apply, ← X.map_comp, ← op_comp, eV.hom_inv_id, op_id, X.map_id] at h2
      exact Subtype.ext h2
    · intro t
      obtain ⟨s', hs'⟩ := hSpec_bij.2 ⟨P.map eV.inv.op t.1, by
        rw [NatTrans.naturality_apply]
        change eV.inv ≫ q.app (op V) t.1 = fSpec ≫ uT
        rw [t.2, ← hcomp, Iso.inv_hom_id_assoc]⟩
      refine ⟨⟨X.map eV.hom.op s'.1, by
        rw [NatTrans.naturality_apply]
        change eV.hom ≫ p.app (op (Spec (.of RV))) s'.1 = fU ≫ U.1.ι
        rw [s'.2, hcomp]⟩, ?_⟩
      apply Subtype.ext
      show Φ.app (op V) (X.map eV.hom.op s'.1) = t.1
      have hval : Φ.app (op (Spec Γ(V, ⊤))) s'.1 = P.map eV.inv.op t.1 := congrArg Subtype.val hs'
      rw [NatTrans.naturality_apply Φ, hval]
      rw [← types_comp_apply, ← P.map_comp, ← op_comp, eV.hom_inv_id, op_id, P.map_id]
      rfl
  -- Step 2: Zariski sheafness upgrades `hAff` to all schemes `V`.
  have hX_zar : Presieve.IsSheaf Scheme.zariskiTopology X :=
    Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
      Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      ((isSheaf_iff_isSheaf_of_type _ _).1 hX.isSheaf)
  have hP_zar : Presieve.IsSheaf Scheme.zariskiTopology P :=
    Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
      Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      ((isSheaf_iff_isSheaf_of_type _ _).1 hP.isSheaf)
  have hcov_affine : ∀ (V : Scheme.{u}) (f : V ⟶ T₀),
      ∃ (W : V → V.Opens) (U : V → T₀.affineOpens) (fU : ∀ v, (W v : Scheme.{u}) ⟶ (U v).1),
        (∀ v, v ∈ W v) ∧ (∀ v, IsAffineOpen (W v)) ∧
        (∀ v, fU v ≫ (U v).1.ι = (W v).ι ≫ f) := by
    intro V f
    have hpt : ∀ v : V, ∃ (W : V.Opens) (U : T₀.affineOpens) (fU : (W : Scheme.{u}) ⟶ U.1),
        v ∈ W ∧ IsAffineOpen W ∧ fU ≫ U.1.ι = W.ι ≫ f := by
      intro v
      obtain ⟨_, ⟨U, hUaff, rfl⟩, hfv, -⟩ :=
        T₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f v)) isOpen_univ
      obtain ⟨_, ⟨W, hWaff, rfl⟩, hv, hWsub⟩ :=
        V.isBasis_affineOpens.exists_subset_of_mem_open
          (show v ∈ ((f ⁻¹ᵁ U : V.Opens) : Set V) from hfv) (f ⁻¹ᵁ U).isOpen
      have hle : W ≤ f ⁻¹ᵁ U := hWsub
      refine ⟨W, ⟨U, hUaff⟩, f.resLE U W hle, hv, hWaff, f.resLE_comp_ι hle⟩
    choose W U fU hv hWaff hcomm using hpt
    exact ⟨W, U, fU, hv, hWaff, hcomm⟩
  have hInj : ∀ (V : Scheme.{u}), Function.Injective (Φ.app (op V)) := by
    intro V s₁ s₂ hs
    let f : V ⟶ T₀ := p.app (op V) s₁
    have hp₂ : p.app (op V) s₂ = f := by
      rw [← hΦ_app V s₂, ← hs, hΦ_app V s₁]
    obtain ⟨W, U, fU, hv, hWaff, hcomm⟩ := hcov_affine V f
    have hmem : Sieve.ofArrows (fun v => (W v : Scheme.{u})) (fun v => (W v).ι) ∈
        Scheme.zariskiTopology V :=
      Precoverage.generate_mem_toGrothendieck
        ((Scheme.ofArrows_mem_precoverage_iff @IsOpenImmersion).2
          ⟨fun v => ⟨v, by rw [Scheme.Opens.range_ι]; exact hv v⟩, fun _ => inferInstance⟩)
    refine (Presieve.isSeparatedFor_iff_generate.2 (hX_zar.isSeparated _ hmem)).ext ?_
    rintro _ _ ⟨v⟩
    have : IsAffine (W v : Scheme.{u}) := hWaff v
    have h1 := (hAff (U v) (W v) (fU v)).1
      (a₁ := ⟨X.map (W v).ι.op s₁, by
        rw [NatTrans.naturality_apply]
        change (W v).ι ≫ p.app (op V) s₁ = fU v ≫ (U v).1.ι
        exact (hcomm v).symm⟩)
      (a₂ := ⟨X.map (W v).ι.op s₂, by
        rw [NatTrans.naturality_apply]
        change (W v).ι ≫ p.app (op V) s₂ = fU v ≫ (U v).1.ι
        rw [hp₂]
        exact (hcomm v).symm⟩)
      (Subtype.ext (by
        show Φ.app _ (X.map (W v).ι.op s₁) = Φ.app _ (X.map (W v).ι.op s₂)
        rw [NatTrans.naturality_apply Φ, NatTrans.naturality_apply Φ, hs]))
    exact congrArg Subtype.val h1
  have hSurj : ∀ (V : Scheme.{u}), Function.Surjective (Φ.app (op V)) := by
    intro V t
    let f : V ⟶ T₀ := q.app (op V) t
    obtain ⟨W, U, fU, hv, hWaff, hcomm⟩ := hcov_affine V f
    let R : Presieve V := Presieve.ofArrows (fun v => (W v : Scheme.{u})) (fun v => (W v).ι)
    have hRmem : Sieve.generate R ∈ Scheme.zariskiTopology V :=
      Precoverage.generate_mem_toGrothendieck
        ((Scheme.ofArrows_mem_precoverage_iff @IsOpenImmersion).2
          ⟨fun v => ⟨v, by rw [Scheme.Opens.range_ι]; exact hv v⟩, fun _ => inferInstance⟩)
    have hloc : ∀ v : V, ∃ s : X.obj (op (W v : Scheme.{u})),
        p.app (op (W v : Scheme.{u})) s = fU v ≫ (U v).1.ι ∧
        Φ.app (op (W v : Scheme.{u})) s = P.map (W v).ι.op t := by
      intro v
      have : IsAffine (W v : Scheme.{u}) := hWaff v
      obtain ⟨⟨s, hs⟩, hΦs⟩ := (hAff (U v) (W v) (fU v)).2
        ⟨P.map (W v).ι.op t, by
          rw [NatTrans.naturality_apply]
          change (W v).ι ≫ q.app (op V) t = fU v ≫ (U v).1.ι
          exact (hcomm v).symm⟩
      exact ⟨s, hs, congrArg Subtype.val hΦs⟩
    choose sv hpsv hΦsv using hloc
    have hcompat : Presieve.Arrows.Compatible X (fun v => (W v).ι) sv := fun v₁ v₂ Z g₁ g₂ heq => by
      apply hInj Z
      show Φ.app (op Z) (X.map g₁.op (sv v₁)) = Φ.app (op Z) (X.map g₂.op (sv v₂))
      rw [NatTrans.naturality_apply Φ, NatTrans.naturality_apply Φ, hΦsv v₁, hΦsv v₂,
        ← types_comp_apply, ← P.map_comp, ← op_comp, ← types_comp_apply, ← P.map_comp, ← op_comp,
        heq]
    have hsheafFor : Presieve.IsSheafFor X R :=
      (Presieve.isSheafFor_iff_generate R).2 (hX_zar _ hRmem)
    obtain ⟨s, hs⟩ :=
      ((Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible X (fun v => (W v).ι)).1
        hsheafFor).2 ⟨sv, hcompat⟩
    have hsv : ∀ v : V, X.map (W v).ι.op s = sv v := fun v =>
      congrFun (congrArg Subtype.val hs) v
    refine ⟨s, ?_⟩
    refine (Presieve.isSeparatedFor_iff_generate.2 (hP_zar.isSeparated _ hRmem)).ext ?_
    rintro _ _ ⟨v⟩
    rw [← NatTrans.naturality_apply Φ, hsv v]
    exact hΦsv v
  exact (NatTrans.isIso_iff_isIso_app Φ).2 (fun V =>
    (CategoryTheory.isIso_iff_bijective _).2 ⟨hInj V.unop, hSurj V.unop⟩)

end HodgeAtoms.Stack
