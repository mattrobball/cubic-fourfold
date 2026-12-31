module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.ChangeOfBigSiteAlgebraSheaf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_lfp
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation.LimitPreservingIff
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.EnlargementAboveCardinal
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleDescentSurjective
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.Fppf
import StacksFrontier.CategoryTheory.FiberedCategory.ElementsSection
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartFppfDescent
import StacksFrontier.AlgebraicGeometry.Spaces.CohenMacaulay.EtaleCharts
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation.LimitPreservingFunctorOfPoints
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationSliceGlueing.FppfMayerVietoris
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import Mathlib.RingTheory.FiniteType
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Types.Pullbacks


/-!
# Step B of the enlargement: extending the comparison from B to B'

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement`:
given the representing algebraic space `G'` over `T` on `B'` from step A, locally of finite
presentation over `T`, and an isomorphism over `B` between its restriction and the restriction
of `F`, extend the isomorphism to `B'`: smoothness gives local finite presentation, so every
affine chart of an etale atlas of `G'` and of its overlaps over `T` (which lies in `B`) is
already a `B`-scheme (`BigFppfSite.contains_of_locallyOfFinitePresentation` over affine opens
of `T`); hence the comparison over `B` descends along those charts and along the etale
presentation `pi` of `F`, whose scheme lies in `B`, to an isomorphism over `B'`, and the
representing equivalence for `G'` transports to `F`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- A morphism `Φ : X ⟶ P` over `yoneda.obj T₀` from a TauCeti algebraic space `X` (lfp over
`T₀`, with étale presentation in `B₀`) to an fppf sheaf `P` over `T₀` which is bijective on
`B₀` and whose restriction to every enlargement of `B₀` containing a fixed étale presentation
scheme of `P` is an algebraic space locally of finite presentation over `T₀`, is an
isomorphism on all schemes. The proof first compares points over affine schemes mapping to
an affine open of `T₀` by writing both sides as limits over finitely generated subalgebras
(stages lying in `B₀`, where the comparison is known), then glues along a Zariski cover by
affine opens. -/
private theorem isIso_of_lfp_extend
    (T₀ : Scheme.{u}) (X P : SchemePresheaf.{u})
    (p : X ⟶ yoneda.obj T₀) (q : P ⟶ yoneda.obj T₀)
    (hX : Spaces.IsAlgebraicSpace X) (hP : Presheaf.IsSheaf Scheme.fppfTopology P)
    (πX : EtalePresentation X)
    (hlfpX : LocallyOfFinitePresentation (yoneda.preimage (πX.a ≫ p)))
    (πP : EtalePresentation P)
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT₀ : B₀.Contains T₀) (hπX : B₀.Contains πX.U)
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
    obtain ⟨B', hcont, hμ_B'⟩ :=
      Stacks.AlgebraicGeometry.BigFppfSite.exists_isContained_lt_cutoff B₀
        (max (Stacks.AlgebraicGeometry.Scheme.size (Spec (.of RV))) (Stacks.AlgebraicGeometry.Scheme.size πP.U))
    have hRV_B' : B'.Contains (Spec (.of RV)) :=
      (le_max_left _ _).trans_lt hμ_B'
    have hπP' : B'.Contains πP.U := (le_max_right _ _).trans_lt hμ_B'
    have hT' : B'.Contains T₀ := hcont.1 T₀ hT₀
    have hπ' : B'.Contains πX.U := hcont.1 πX.U hπX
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
      StacksBridge.isAlgebraicSpace_spaceRestriction B' T₀ hT' X hX p πX hπ'
    have hGX_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' T₀ hT' (Stacks.AlgebraicGeometry.Space.toYonedaId B' T₀ hT' GX) :=
      (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff B' T₀ hT' X p πX hπ' hGX_alg).2 hlfpX
    obtain ⟨hGP_alg, hGP_lfp⟩ := hP_site B' hT' hcont hπP'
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
      ((isSheaf_iff_isSheaf_of_type _ _).1 hP)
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

/-- Step B of the enlargement: extend the isomorphism over `B` between the restriction of the
locally finitely presented representing space `G'` on `B'` and the restriction of `F` to an
isomorphism over `B'`, by descent along affine charts of `G'` (already `B`-schemes by local
finite presentation over `T`) and along the etale presentation of `F` whose scheme lies in
`B`; conclude that the restriction of `F` to `B'` represents the restricted 2-fibre product. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement_extend"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_enlargement_extend
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hlink : HEq pOver.left p) (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B)
    (hpres : ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUaB : B.Contains Ua)
      (hB0B' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B),
        ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
            B (⊤_ Scheme.{u}) hSB
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver).hom),
          Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
              B (⊤_ Scheme.{u}) hSB
              (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB)
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
              hrep ∧
          Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
              B (⊤_ Scheme.{u}) hSB
              (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B (⊤_ Scheme.{u}) hSB)
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
              hrep)
    (T : Scheme.{u}) (hT : B.Contains T)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳eq : HEq t𝒳 t)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T)
    (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
    (hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
        (y.obj W) =
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT G)
    (hequiv : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
          (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
        y
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).p))
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hiso : Nonempty ((StacksBridge.spaceRestriction B T hT F q).toFunctor ≅ G))
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
    (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
    (hT' : B'.Contains T)
    (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
    (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
    (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
        (y'.obj W) =
      (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (G' : (Stacks.AlgebraicGeometry.BigFppfOver B' T hT')ᵒᵖ ⥤ Type u)
    (K : Stacks.AlgebraicGeometry.BigFppfOver B T hT ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' T hT')
    (hG' : Stacks.AlgebraicGeometry.IsAlgebraicSpace B' T hT' G')
    (hequiv' : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
              (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
            y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (G' ⋙ typeToCat)).p))
    (hlfp' : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' T hT'
      (Stacks.AlgebraicGeometry.Space.toYonedaId B' T hT' G'))
    (hKfull : K.Full) (hKfaithful : K.Faithful)
    (hKobj : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T hT, K.obj W =
      Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained
        hBB' W.left.property) W.hom.hom)
    (hKmap : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B T hT} (f : W ⟶ W'), HEq (K.map f).left.hom f.left.hom)
    (hisoB : Nonempty ((K.op ⋙ G') ≅ (StacksBridge.spaceRestriction B T hT F q).toFunctor)) :
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
              (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
            y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
      (Stacks.CategoryTheory.presheafOfCategories
        ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p) := by
  classical
  obtain ⟨e1⟩ := hisoB
  obtain ⟨F', hF', q', π', hπ'B', ⟨e'⟩⟩ :=
    StacksBridge.exists_spaceRestriction_iso B' T hT' G' hG'
  have hschK : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T hT,
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W := by
    intro W
    rw [hKobj W]
    rfl
  have hmapK : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B T hT} (f : W ⟶ W'),
      HEq ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').map (K.map f))
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).map f) := fun f => hKmap f
  have hcast_obj : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T hT,
      F'.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W))) =
        F'.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W)) :=
    fun W => congrArg (fun S => F'.obj (op S)) (hschK W)
  have hop_heq : ∀ {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'},
      X = X' → Y = Y' → HEq f f' → HEq f.op f'.op := by
    intro X Y X' Y' f f' hX hY hf
    subst hX
    subst hY
    obtain rfl := eq_of_heq hf
    rfl
  have hstrK : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T hT,
      HEq (B'.inclusion.map (K.obj W).hom) (B.inclusion.map W.hom) := by
    intro W
    rw [hKobj W]
    exact HEq.refl _
  have heq_comp : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y Z X' Y' Z' : C}
      {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'},
      X = X' → Y = Y' → Z = Z' → HEq f f' → HEq g g' → HEq (f ≫ g) (f' ≫ g') := by
    intro C _ X Y Z X' Y' Z' f g f' g' hX hY hZ hf hg
    subst hX
    subst hY
    subst hZ
    obtain rfl := eq_of_heq hf
    obtain rfl := eq_of_heq hg
    rfl
  -- The comparison over `B`: `F|B ⟶ F'|B` through `G'`.
  let g : (StacksBridge.spaceRestriction B T hT F q).toFunctor ⟶
      (StacksBridge.spaceRestriction B T hT F' q').toFunctor :=
    { app := fun W => ↾fun x =>
        (⟨F'.map (eqToHom (congrArg Opposite.op (hschK W.unop)))
          (e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x)).1, by
          have hy := (StacksBridge.mem_spaceRestriction_iff B' T hT' F' q'
            (op (K.obj W.unop))
            (e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x)).1).1
            (e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x)).2
          rw [StacksBridge.mem_spaceRestriction_iff, NatTrans.naturality_apply, hy]
          change (eqToHom (congrArg Opposite.op (hschK W.unop))).unop ≫
              B'.inclusion.map (K.obj W.unop).hom = B.inclusion.map W.unop.hom
          rw [eqToHom_unop]
          apply eq_of_heq
          refine HEq.trans (@heq_comp Scheme.{u} _
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W.unop)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W.unop)) T
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W.unop)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W.unop) T
            (eqToHom (congrArg Opposite.unop (congrArg Opposite.op (hschK W.unop)).symm))
            (B'.inclusion.map (K.obj W.unop).hom) (𝟙 _) (B.inclusion.map W.unop.hom)
            rfl (hschK W.unop) rfl
            (CategoryTheory.eqToHom_heq_id_dom _ _ (hschK W.unop).symm)
            (hstrK W.unop)) ?_
          exact heq_of_eq (Category.id_comp _)⟩ :
          (StacksBridge.spaceRestriction B T hT F' q').toFunctor.obj W)
      naturality := by
        intro W' W φ
        apply CategoryTheory.ConcreteCategory.hom_ext
        intro x
        simp only [CategoryTheory.comp_apply]
        apply Subtype.ext
        have hnat1 : e1.inv.app W (((StacksBridge.spaceRestriction B T hT F q).toFunctor).map φ x) =
            G'.map (K.map φ.unop).op (e1.inv.app W' x) := e1.inv.naturality_apply φ x
        have hnat2 : (e'.inv.app (op (K.obj W.unop))
              (G'.map (K.map φ.unop).op (e1.inv.app W' x))).1 =
            F'.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').map (K.map φ.unop)).op
              (e'.inv.app (op (K.obj W'.unop)) (e1.inv.app W' x)).1 :=
          congrArg Subtype.val
            (e'.inv.naturality_apply (K.map φ.unop).op (e1.inv.app W' x))
        show F'.map (eqToHom (congrArg Opposite.op (hschK W.unop)))
            (e'.inv.app (op (K.obj W.unop)) (e1.inv.app W _)).1 =
          F'.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).map φ.unop).op
            (F'.map (eqToHom (congrArg Opposite.op (hschK W'.unop)))
              (e'.inv.app (op (K.obj W'.unop)) (e1.inv.app W' x)).1)
        rw [hnat1, hnat2]
        simp only [← CategoryTheory.comp_apply]
        rw [← F'.map_comp, ← F'.map_comp]
        congr 1
        congr 1
        congr 1
        apply eq_of_heq
        have step1 : HEq (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').map (K.map φ.unop)).op ≫
              eqToHom (congrArg Opposite.op (hschK W.unop)))
            (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').map (K.map φ.unop)).op) := by
          refine HEq.trans (heq_comp rfl rfl (congrArg Opposite.op (hschK W.unop)).symm
            (HEq.refl _)
            (CategoryTheory.eqToHom_heq_id_dom _ _
              (congrArg Opposite.op (hschK W.unop)))) ?_
          exact heq_of_eq (Category.comp_id _)
        have step2 : HEq (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').map (K.map φ.unop)).op)
            (eqToHom (congrArg Opposite.op (hschK W'.unop)) ≫
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).map φ.unop).op) := by
          refine HEq.trans (hop_heq (hschK W.unop) (hschK W'.unop) (hmapK φ.unop)) ?_
          refine HEq.trans (heq_of_eq (Category.id_comp _).symm) ?_
          exact (heq_comp (congrArg Opposite.op (hschK W'.unop)) rfl rfl
            (CategoryTheory.eqToHom_heq_id_cod _ _
              (congrArg Opposite.op (hschK W'.unop))) (HEq.refl _)).symm
        exact step1.trans step2 }
  have hg_bij : ∀ W : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ, Function.Bijective (g.app W) := by
    intro W
    have h1 : Function.Bijective (e1.inv.app W) :=
      (CategoryTheory.isIso_iff_bijective _).1
        (CategoryTheory.NatIso.isIso_app_of_isIso _ _)
    have h2 : Function.Bijective (e'.inv.app (op (K.obj W.unop))) :=
      (CategoryTheory.isIso_iff_bijective _).1
        (CategoryTheory.NatIso.isIso_app_of_isIso _ _)
    constructor
    · intro x₁ x₂ h
      have hh : (e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x₁)).1 =
          (e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x₂)).1 := by
        have hv : F'.map (eqToHom (congrArg Opposite.op (hschK W.unop)))
              (e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x₁)).1 =
            F'.map (eqToHom (congrArg Opposite.op (hschK W.unop)))
              (e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x₂)).1 :=
          congrArg Subtype.val h
        exact ((CategoryTheory.isIso_iff_bijective _).1
          (inferInstance : IsIso (F'.map
            (eqToHom (congrArg Opposite.op (hschK W.unop)))))).1 hv
      have hh2 : e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x₁) =
          e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x₂) := Subtype.ext hh
      exact h1.1 (h2.1 hh2)
    · intro t
      obtain ⟨y0, hy0⟩ := ((CategoryTheory.isIso_iff_bijective _).1
        (inferInstance : IsIso (F'.map
          (eqToHom (congrArg Opposite.op (hschK W.unop)))))).2 t.1
      have hymem : y0 ∈ (StacksBridge.spaceRestriction B' T hT' F' q').obj
          (op (K.obj W.unop)) := by
        have ht : q'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W.unop)) t.1 =
            B.inclusion.map W.unop.hom :=
          (StacksBridge.mem_spaceRestriction_iff B T hT F' q' W t.1).1 t.2
        rw [StacksBridge.mem_spaceRestriction_iff]
        have hnat : q'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W.unop))
              (F'.map (eqToHom (congrArg Opposite.op (hschK W.unop))) y0) =
            eqToHom (hschK W.unop).symm ≫ q'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj
              (K.obj W.unop))) y0 := by
          rw [NatTrans.naturality_apply]
          simp
        rw [hy0, ht] at hnat
        apply eq_of_heq
        have step1 : HEq (q'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W.unop))) y0)
            (eqToHom (hschK W.unop).symm ≫
              q'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W.unop))) y0) := by
          refine HEq.trans (heq_of_eq (Category.id_comp _).symm) ?_
          exact (@heq_comp Scheme.{u} _
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W.unop)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W.unop)) T
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W.unop))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W.unop)) T
            (eqToHom (hschK W.unop).symm)
            (q'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W.unop))) y0)
            (𝟙 _) (q'.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj W.unop))) y0)
            (hschK W.unop).symm rfl rfl
            (CategoryTheory.eqToHom_heq_id_cod _ _ (hschK W.unop).symm)
            (HEq.refl _)).symm
        exact step1.trans ((heq_of_eq hnat.symm).trans (hstrK W.unop).symm)
      obtain ⟨s, hs⟩ := h2.2 ⟨y0, hymem⟩
      obtain ⟨x, hx⟩ := h1.2 s
      refine ⟨x, ?_⟩
      apply Subtype.ext
      show F'.map (eqToHom (congrArg Opposite.op (hschK W.unop)))
          (e'.inv.app (op (K.obj W.unop)) (e1.inv.app W x)).1 = t.1
      rw [hx, hs]
      exact hy0
  have hKTO : K ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT' = Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT := by
    apply CategoryTheory.Functor.hext hschK
    intro X Y f
    exact hmapK f
  have htermB' : Limits.IsTerminal (yoneda.obj (Over.mk (𝟙 (B'.obj hT')))) :=
    (Over.mkIdTerminal (X := B'.obj hT')).isTerminalObj yoneda _
  have htermB : Limits.IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hT)))) :=
    (Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _
  -- `G'` is limit preserving on `B'` (Stacks 05N0, from `hlfp'`).
  have hterm_iso_B' : yoneda.obj (Over.mk (𝟙 (B'.obj hT'))) ≅
      ⊤_ ((Stacks.AlgebraicGeometry.BigFppfOver B' T hT')ᵒᵖ ⥤ Type u) :=
    { hom := Limits.terminal.from _
      inv := htermB'.from _
      hom_inv_id := htermB'.hom_ext _ _
      inv_hom_id := Limits.terminal.hom_ext _ _ }
  have hterm_iso_B : yoneda.obj (Over.mk (𝟙 (B.obj hT))) ≅
      ⊤_ ((Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u) :=
    { hom := Limits.terminal.from _
      inv := htermB.from _
      hom_inv_id := htermB.hom_ext _ _
      inv_hom_id := Limits.terminal.hom_ext _ _ }
  have hlimG' : Stacks.AlgebraicGeometry.LimitPreserving (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT') G' := by
    have hlfp_term : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' T hT' (Limits.terminal.from G') :=
      Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B' T hT' _
        (Limits.terminal.from G') (𝟙 G')
        (hterm_iso_B'.hom)
        (Limits.terminal.hom_ext _ _) hlfp'
    exact (Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_terminal_iff_limitPreserving
      B' T hT' hG').1 hlfp_term
  -- Transport limit preservation along `K` and the isomorphism `e1`.
  have hlimFB : Stacks.AlgebraicGeometry.LimitPreserving (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT)
      (StacksBridge.spaceRestriction B T hT F q).toFunctor := by
    intro I _ _ D c hc haff hptaff
    have hc' : Limits.IsLimit ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').mapCone (K.mapCone c)) := by
      have hc1 : Limits.IsLimit ((K ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').mapCone c) := by
        rw [hKTO]
        exact hc
      exact Limits.IsLimit.ofIsoLimit hc1 (CategoryTheory.Functor.mapConeMapCone (H := K) (H' := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT') c).symm
    have haff' : ∀ i, IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj ((D ⋙ K).obj i)) := by
      intro i
      show IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj (D.obj i)))
      rw [hschK (D.obj i)]
      exact haff i
    have hpt' : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.mapCone c).pt) := by
      show IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj (K.obj c.pt))
      rw [hschK c.pt]
      exact hptaff
    obtain ⟨hcol⟩ := hlimG' I (D ⋙ K) (K.mapCone c) hc' haff' hpt'
    exact ⟨CategoryTheory.Limits.IsColimit.mapCoconeEquiv e1 hcol⟩
  have halgFB : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT
      (StacksBridge.spaceRestriction B T hT F q).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B T hT F hF q π hπ
  have hFB_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T hT
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT (StacksBridge.spaceRestriction B T hT F q).toFunctor) := by
    have hlfp_term : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T hT
        (Limits.terminal.from (StacksBridge.spaceRestriction B T hT F q).toFunctor) :=
      (Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_terminal_iff_limitPreserving
        B T hT halgFB).2 hlimFB
    exact Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B T hT
      (Limits.terminal.from (StacksBridge.spaceRestriction B T hT F q).toFunctor)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT (StacksBridge.spaceRestriction B T hT F q).toFunctor)
      (𝟙 _) (hterm_iso_B.inv)
      (htermB.hom_ext _ _) hlfp_term
  have hπ_lfp : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ q)) :=
    (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff
      B T hT F q π hπ halgFB).1 hFB_lfp
  have halgF'B' : Stacks.AlgebraicGeometry.IsAlgebraicSpace B' T hT'
      (StacksBridge.spaceRestriction B' T hT' F' q').toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B' T hT' F' hF' q' π' hπ'B'
  have hF'B'_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' T hT'
      (Stacks.AlgebraicGeometry.Space.toYonedaId B' T hT'
        (StacksBridge.spaceRestriction B' T hT' F' q').toFunctor) :=
    Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B' T hT'
      (Stacks.AlgebraicGeometry.Space.toYonedaId B' T hT' G')
      (Stacks.AlgebraicGeometry.Space.toYonedaId B' T hT'
        (StacksBridge.spaceRestriction B' T hT' F' q').toFunctor)
      e'.inv (𝟙 _) (htermB'.hom_ext _ _) hlfp'
  have hπ'_lfp : LocallyOfFinitePresentation (yoneda.preimage (π'.a ≫ q')) :=
    (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff
      B' T hT' F' q' π' hπ'B' halgF'B').1 hF'B'_lfp
  have hP_site : ∀ (B2 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT2 : B2.Contains T),
      Stacks.AlgebraicGeometry.IsContained (τ := .fppf) B B2 → B2.Contains π'.U →
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B2 T hT2
        (StacksBridge.spaceRestriction B2 T hT2 F' q').toFunctor ∧
      Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B2 T hT2
        (Stacks.AlgebraicGeometry.Space.toYonedaId B2 T hT2
          (StacksBridge.spaceRestriction B2 T hT2 F' q').toFunctor) := by
    intro B2 hT2 _ hπ'2
    have halg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B2 T hT2
        (StacksBridge.spaceRestriction B2 T hT2 F' q').toFunctor :=
      StacksBridge.isAlgebraicSpace_spaceRestriction B2 T hT2 F' hF' q' π' hπ'2
    exact ⟨halg,
      (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff
        B2 T hT2 F' q' π' hπ'2 halg).2 hπ'_lfp⟩
  obtain ⟨Φ, ⟨hΦq, hΦapp⟩, -⟩ :=
    StacksBridge.existsUnique_hom_of_spaceRestriction B T hT hF.isSheaf hF'.isSheaf q q' π hπ g
  have hbij : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T hT,
      Function.Bijective (fun s : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj (op W) =>
        (⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W)) s.1, by
          rw [StacksBridge.mem_spaceRestriction_iff]
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦq (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W))) s.1
          exact h1.trans
            ((StacksBridge.mem_spaceRestriction_iff B T hT F q (op W) s.1).1 s.2)⟩ :
          (StacksBridge.spaceRestriction B T hT F' q').toFunctor.obj (op W))) := by
    intro W
    constructor
    · intro s₁ s₂ hs
      have h2 : g.app (op W) s₁ = g.app (op W) s₂ := by
        apply Subtype.ext
        rw [hΦapp (op W) s₁, hΦapp (op W) s₂]
        exact congrArg Subtype.val hs
      exact (hg_bij (op W)).1 h2
    · intro t
      obtain ⟨s, hs⟩ := (hg_bij (op W)).2 t
      refine ⟨s, ?_⟩
      apply Subtype.ext
      show Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj W)) s.1 = t.1
      rw [← hΦapp (op W) s, hs]
  haveI : IsIso Φ :=
    isIso_of_lfp_extend T F F' q q' hF
      hF'.isSheaf π hπ_lfp π' B hT hπ Φ hΦq hbij
      hP_site
  have hisoB' : (StacksBridge.spaceRestriction B' T hT' F q).toFunctor ≅ G' := by
    have hrest_iso : IsIso (StacksBridge.spaceRestrictionMap (B := B') (S := T)
        (hS := hT') (q := q) (q' := q') Φ hΦq) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro X
      rw [CategoryTheory.isIso_iff_bijective]
      have hΦbij : Function.Bijective (Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj X.unop))) :=
        (CategoryTheory.isIso_iff_bijective
          (Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj X.unop)))).1
          (CategoryTheory.NatIso.isIso_app_of_isIso Φ _)
      have hcoe : ∀ (s : (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.obj X),
          ((StacksBridge.spaceRestrictionMap Φ hΦq).app X s).1 =
            Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj X.unop)) s.1 := by
        intro s
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (StacksBridge.spaceRestrictionMap_comp_ι Φ hΦq) X) s
        simpa using h
      constructor
      · intro s₁ s₂ hs
        apply Subtype.ext
        apply hΦbij.1
        rw [← hcoe s₁, ← hcoe s₂]
        exact congrArg Subtype.val hs
      · intro t
        obtain ⟨s, hs⟩ := hΦbij.2 t.1
        refine ⟨⟨s, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q X s).2 ?_⟩, ?_⟩
        · have ht := (StacksBridge.mem_spaceRestriction_iff B' T hT' F' q' X t.1).1 t.2
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦq (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' T hT').obj X.unop))) s
          simp only [NatTrans.comp_app, CategoryTheory.comp_apply] at h1
          rw [hs] at h1
          exact h1.symm.trans ht
        · apply Subtype.ext
          rw [hcoe]
          exact hs
    exact (asIso (StacksBridge.spaceRestrictionMap Φ hΦq)).trans e'
  exact ⟨hequiv'.some.trans
    (Stacks.CategoryTheory.PresheafOfCategories.equivalenceOverOfIso hisoB'.symm)⟩

end HodgeAtoms.Stack
