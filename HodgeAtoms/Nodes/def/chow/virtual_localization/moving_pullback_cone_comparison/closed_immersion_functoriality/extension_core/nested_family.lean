module
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_frames
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_frames
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.local_atlas

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_product_class
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_image
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_flat_closure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_nested_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_point_atlas
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.local_family

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.normalized_input
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Opposite TopologicalSpace Order
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation
open scoped Classical

open scoped AlgebraicGeometry
open Ideal.extendedReesAlgebra HodgeAtoms.extendedReesAlgebra

/-- Compatible obstruction theories admit a simultaneous system of normal cone charts.
The chart coordinates track both axis maps and the common central fibre. -/
theorem coneSpecialization_nestedFamily
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    (closed : HodgeAtoms.Stack.IsClosedImmersion w.left)
    (e : (w.left ≫ p.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      q.left ≫ 𝟙 B.X.toSchPseudofunctor)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
      (hκ : κ.hom.f (-1) = (HomologicalComplex.doubleXIso₀ (E.resolution.d (-1) 0)
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide)).hom)
      (_ : κ.hom.f 0 = (HomologicalComplex.doubleXIso₁ (E.resolution.d (-1) 0)
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide) (by decide)).hom)
      (cone : ClosedSubstack hE.V₁.total)
      (crit : ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → hE.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hM.1 hB.1 E.presentation (E.resolution.d (-1) 0) (DerivedCategory.Q.map κ.hom ≫ E.morphism) hE.M₁ hE.dualIso₁ c w s)
        (_ : ∀ x : M.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : hE.V₁.total.toSchPseudofunctor.CoGrothendieck),
        cone.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve hE.δ Good ((Pseudofunctor.CoGrothendieck.map hE.V₁.proj).obj y) (hE.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base)
      (κ'' : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E''.resolution.d (-1) 0) (by decide) ≅ E''.resolution)
      (hκ' : κ''.hom.f (-1) = (HomologicalComplex.doubleXIso₀ (E''.resolution.d (-1) 0)
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide)).hom)
      (_ : κ''.hom.f 0 = (HomologicalComplex.doubleXIso₁ (E''.resolution.d (-1) 0)
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide) (by decide)).hom)
      (cone'' : ClosedSubstack hE''.V₁.total)
      (crit'' : ∀ (Good : ∀ (c : RelativeConeEmbeddingChart q.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → hE''.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hW.1 hB.1 E''.presentation (E''.resolution.d (-1) 0) (DerivedCategory.Q.map κ''.hom ≫ E''.morphism) hE''.M₁ hE''.dualIso₁ c w s)
        (_ : ∀ x : W.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : hE''.V₁.total.toSchPseudofunctor.CoGrothendieck),
        cone''.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve hE''.δ Good ((Pseudofunctor.CoGrothendieck.map hE''.V₁.proj).obj y) (hE''.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base)
    (N : StackFiniteLocallyFreeModule W.X)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (P : DifferentialStackModules W.X)
    («ε» : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    letI : (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose
    ∀ (f : ((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ⟶ E''.resolution)
      (g : E''.resolution.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
      (_ : IsIso (f.f 0)) (_ : (ShortComplex.mk (f.f (-1)) g zero).ShortExact)
      (_ : ((Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution ≫
          DerivedCategory.Q.map f) ≫ E''.morphism ≫
            (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
        (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫
          (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
            (𝟙 B.X.toSchPseudofunctor) e E.presentation E''.presentation).val ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _),
      ∃ (ν : StackConormalSurjection w.left N)
        (G : NormalConeEmbeddingInBundle w hW c
          (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N)),
        G.IsInducedBy (𝟙 M.X.toSchPseudofunctor)
          (λ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≪≫
            (ρ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left)).symm) ν ∧
        let V := bundleTotalSpace hM.1 hE.V₁
        let V'' := bundleTotalSpace hW.1 hE''.V₁
        let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left hE.M₁)
          (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N)
        ∀ (z : StackOver.Hom W V), z.left = w.left.vcomp hE.V₁.zero →
        ∃ (L : NormalConeEmbeddingInBundle z hW (r₁ + c) total)
          -- the deformation of `z` lies over the deformation of `w`
          (n : StackOver.Hom L.deformation.total G.deformation.total)
          (n₀ : StackOver.Hom (L.deformation.zero.toStackOver L.deformation.total)
            (G.deformation.zero.toStackOver G.deformation.total))
          (pr : StackOver.Hom (bundleTotalSpace hW.1 L.bundle) (bundleTotalSpace hW.1 G.bundle))
          -- the subbundle `N` of the bundle of `E''`, its normal cone, and the total space of the sum
          (i : StackOver.Hom (bundleTotalSpace hW.1 G.bundle) V'')
          (I : NormalConeEmbeddingInBundle i G.bundleFinite r₁
            (stackFiniteLocallyFree_pullback (bundleProj hW.1 G.bundle).left
              (stackFiniteLocallyFree_pullback w.left hE.M₁)))
          (a : StackOver.Hom (bundleTotalSpace G.bundleFinite.1 I.bundle)
            (bundleTotalSpace hW.1 L.bundle))
          (pa : IsProperMorphismDMStacks I.bundleFinite L.bundleFinite a),
          (n.left.vcomp G.deformation.parameter = L.deformation.parameter ∧
            Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
              (F := L.deformation.total.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
              (n.left.vcomp G.deformation.projection.left)
              (L.deformation.projection.left.vcomp (bundleProj hM.1 hE.V₁).left)) ∧
            IsTwoCartesian n₀.left
              (L.deformation.zero.inclusionOver L.deformation.total).left
              (G.deformation.zero.inclusionOver G.deformation.total).left n.left ∧
            IsTwoCartesian n₀.left L.embed.left G.embed.left pr.left ∧
            IsFlatMorphismDMStacks n.left ∧
            IsPureRelativeDimensionDMStacks n.left r₁ ∧
            IsFlatMorphismDMStacks pr.left ∧
            IsPureRelativeDimensionDMStacks pr.left r₁ ∧
            Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
              (F := (bundleTotalSpace hW.1 L.bundle).X.toSchPseudofunctor)
              (G := W.X.toSchPseudofunctor))
              (pr.left.vcomp (bundleProj hW.1 G.bundle).left)
              (bundleProj hW.1 L.bundle).left)) ∧
          (HodgeAtoms.Stack.IsClosedImmersion i.left ∧
            Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
              (F := (bundleTotalSpace hW.1 G.bundle).X.toSchPseudofunctor)
              (G := W.X.toSchPseudofunctor))
              (i.left.vcomp (bundleProj hW.1 hE''.V₁).left) (bundleProj hW.1 G.bundle).left) ∧
            a.left.IsFiberwiseEquiv ∧
            Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
              (F := (bundleTotalSpace G.bundleFinite.1 I.bundle).X.toSchPseudofunctor)
              (G := W.X.toSchPseudofunctor))
              (a.left.vcomp (bundleProj hW.1 L.bundle).left)
              ((bundleProj G.bundleFinite.1 I.bundle).left.vcomp (bundleProj hW.1 G.bundle).left))) ∧
          ∀ d : ℤ, d = b + (r₀ : ℤ) →
            0 ≤ d →
            let N := bundleTotalSpace hW.1 L.bundle
            let D₁ := L.deformation
            let D₂ := I.deformation
            let CE := cone
            let CE' := cone''
            let embed := L.embed
            let z : StackOver.Hom (D₂.zero.toStackOver D₂.total) N :=
              @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _
                (D₂.zero.toStackOver D₂.total).toOver (bundleTotalSpace G.bundleFinite.1 I.bundle).toOver
                N.toOver I.embed a
              ∃ (M : Type) (_ : Fintype M) (U : M → Scheme.{0}) (_ : ∀ m, IsNoetherian (U m))
              (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) N.X)
              (het : ∀ m, IsRepresentableWith (HoldsViaSome @Etale) (τ m))
              (cover : ∀ η : StackPoints N.X, ∃ (m : M) (x : U m), StackPoints.ofScheme (τ m) x = η)
              (R : M → CommRingCat.{0}) (_ : ∀ m, IsDomain (R m))
              (_ : ∀ m, Algebra k (R m)) (_ : ∀ m, Algebra.FiniteType k (R m))
              (I J : ∀ m, Ideal (R m)) (le : ∀ m, I m ≤ J m)
              (σ δ : M → Type) (_ : ∀ m, Fintype (σ m)) (_ : ∀ m, Fintype (δ m))
              (α : ∀ m, σ m → R m) (β : ∀ m, δ m → R m)
              (ha : ∀ m, I m = Ideal.span (Set.range (α m)))
              (hb : ∀ m, J m = I m ⊔ Ideal.span (Set.range (β m)))
              (G G' : M → CommRingCat.{0})
              (π : ∀ m, (I m).extendedReesAlgebra →+* G m)
              (π' : ∀ m, (J m).extendedReesAlgebra →+* G' m)
              (sur : ∀ m, Function.Surjective (π m)) (sur' : ∀ m, Function.Surjective (π' m))
              (ker : ∀ m, RingHom.ker (π m) = Ideal.span {tInv (I m)})
              (ker' : ∀ m, RingHom.ker (π' m) = Ideal.span {tInv (J m)}),
              let Q := fun m => MvPolynomial (σ m ⊕ δ m) (R m ⧸ J m)
              let V := fun m => Spec (.of (Q m))
              ∃ (q : ∀ m, V m ⟶ U m) (_ : ∀ m, IsLocallyNoetherian (V m))
                (_ : ∀ m, Smooth (q m)) (_ : ∀ m, GeometricallyIntegral (q m))
              (_ : ∀ m, (U m).Over (Spec (.of k))) (_ : ∀ m, (V m).Over (Spec (.of k)))
              (_ : ∀ m, LocallyOfFiniteType (U m ↘ Spec (.of k)))
              (_ : ∀ m, LocallyOfFiniteType (V m ↘ Spec (.of k)))
              (_ : ∀ m, (q m).IsOver (Spec (.of k)))
              (r : M → ℕ) (_ : ∀ m, PureRelativeDimension (r m) (q m))
                (_ : ∀ m, TauCeti.IsPureDimensional (d.toNat + r m) (PrimeSpectrum (R m))),
              (∀ m,
                let b := (schemeStackMap (q m)).vcomp (τ m)
                let R := R m
                let I := I m
                let J := J m
                let α := α m
                let β := β m
                let σ := σ m
                let δ := δ m
                let G := G m
                let G' := G' m
                let π := π m
                let π' := π' m
                let P := MvPolynomial σ (R ⧸ I)
                let Q := MvPolynomial (σ ⊕ δ) (R ⧸ J)
                let c₀ := (MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)
                let c₁ := (MvPolynomial.C (σ := σ ⊕ δ)).comp (Ideal.Quotient.mk J)
                let K : Ideal P := J.map c₀ ⊔ Ideal.span (Set.range MvPolynomial.X)
                let K' : Ideal Q := Ideal.span (Set.range (fun i : σ => MvPolynomial.X (.inl i)))
                let chart := fun {W V : StackOver (Spec (.of k))} {w : StackOver.Hom W V}
                  (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
                  {A : Type} [CommRing A] (R : Type) [CommRing R] (J : Ideal R) (f : R →+* A) {Q : Type} [CommRing Q]
                  (a : StackInGroupoids.Hom D.zero.toStack N.X)
                  (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) N.X)
                  (coord : (Q →+* J.AssociatedGraded) → Prop) =>
                let H := extendedReesAlgebra J
                let t := param J
                let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
                let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
                ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
                  (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
                  (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
                  (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
                  (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of k))))
                  (_ : u.vcomp D.parameter = schemeStackMap p)
                  (_ : p.appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
                  (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
                    CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
                      ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
                  ∃ (c : Q →+* J.AssociatedGraded)
                    (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
                    (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
                      (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
                    (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) a b),
                      coord c
                (∀ f : P →+* G, (∀ a, f (c₀ a) = π (algebraMap R _ a)) →
                  (∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z) →
                  chart D₁ CE (A := G) P K f embed.left b (fun c =>
                    (∀ a, c (c₁ a) = algebraMap P K.AssociatedGraded (c₀ a)) ∧
                    (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
                      Ideal.AssociatedGraded.mk K 1 ⟨MvPolynomial.X i, h⟩) ∧
                    (∀ j : δ, ∃ h, c (MvPolynomial.X (.inr j)) =
                      Ideal.AssociatedGraded.mk K 1 ⟨c₀ (β j), h⟩))) ∧
                (∀ g : Q →+* G', (∀ a, g (c₁ a) = π' (algebraMap R _ a)) →
                  (∀ i z, tInv J * z = algebraMap R _ (Sum.elim α β i) → g (MvPolynomial.X i) = π' z) →
                  chart D₂ CE' (A := G') Q K' g z.left b (fun c =>
                    (∀ a, c (c₁ a) = algebraMap Q K'.AssociatedGraded (c₁ a)) ∧
                    (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
                      Ideal.AssociatedGraded.mk K' 1 ⟨MvPolynomial.X (.inl i), h⟩) ∧
                    (∀ j : δ, c (MvPolynomial.X (.inr j)) =
                      algebraMap Q K'.AssociatedGraded (MvPolynomial.X (.inr j)))))) ∧
              let obj := fun m {S : Scheme.{0}} (a : S ⟶ U m) =>
                ((τ m).app (.mk (op S))).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ U m)) from ⟨⟨a⟩⟩)
              (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ V m) (b : Spec (.of L) ⟶ V n),
                Nonempty (obj m (a ≫ q m) ≅ obj n (b ≫ q n)) →
                ∃ (S : CommRingCat.{0}) (_ : IsDomain S) (I' J' : Ideal S)
                  (f : R m ⟶ S) (g : R n ⟶ S),
                  Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧
                  (I m).map f.hom = I' ∧ (J m).map f.hom = J' ∧
                  (I n).map g.hom = I' ∧ (J n).map g.hom = J' ∧
                  ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (y : S →+* L'),
                    let A := (Spec.preimage (r ≫ a)).hom
                    let B := (Spec.preimage (r ≫ b)).hom
                    (∀ z : R m, A (MvPolynomial.C (Ideal.Quotient.mk (J m) z)) = y (f z)) ∧
                    (∀ z : R n, B (MvPolynomial.C (Ideal.Quotient.mk (J n) z)) = y (g z)) ∧
                    (∀ j : σ n, ∃ h : σ m → S,
                      g (α n j) - ∑ i, h i * f (α m i) ∈ J' * I' ∧
                      B (MvPolynomial.X (.inl j)) = ∑ i, y (h i) * A (MvPolynomial.X (.inl i))) ∧
                    (∀ j : δ n, ∃ h : δ m → S,
                      g (β n j) - ∑ i, h i * f (β m i) ∈ I' ⊔ J' ^ 2 ∧
                      B (MvPolynomial.X (.inr j)) = ∑ i, y (h i) * A (MvPolynomial.X (.inr i)))) := by
  intro f g zero iso ses compat
  refine coneSpecialization_localAtlas hW hM hB w p q closed E hE E'' hE'' κ cone crit κ'' cone'' crit'' N hN ?_
  refine (coneSpecialization_chartFrames hW hM hB w p q closed e E hE E'' hE'' κ hκ κ'' hκ' N hN P «ε»
    f g zero iso ses compat).elim fun ν zz => zz.elim fun j zz => zz.elim fun p' zz =>
    zz.elim fun h zz => zz.elim fun hkl zz => zz.elim fun hs charts => ?_
  refine ⟨ν,j,p',h,hkl,hs,fun η₀ => ?_⟩
  exact coneSpecialization_commonFrames hW hM hB w p q closed E hE E'' hE'' κ κ'' N ν j p' η₀ (charts η₀)

end HodgeAtoms
