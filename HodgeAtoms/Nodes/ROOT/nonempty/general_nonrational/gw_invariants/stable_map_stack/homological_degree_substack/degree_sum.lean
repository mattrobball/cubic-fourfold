module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_of_parametrization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.component_normalization_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_separated
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms
attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- Euler degree is invariant under pullback along a scheme isomorphism. -/
private lemma eulerDegree_pullback_of_isIso {X Y : Scheme} (e : X ≅ Y)
    [X.Over (Spec (CommRingCat.of ℂ))] [Y.Over (Spec (CommRingCat.of ℂ))]
    [e.hom.IsOver (Spec (CommRingCat.of ℂ))] (L : InvertibleSheaf Y) :
    ((InvertibleSheaf.pullback e.hom).obj L).eulerDegree ℂ = L.eulerDegree ℂ := by
  rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def]
  congr 1
  · rw [InvertibleSheaf.pullback_obj_obj]
    exact e.hom.eulerCharBelow_pullback_of_isIso ℂ L.obj 2
  · calc Scheme.Modules.eulerCharBelow ℂ X (InvertibleSheaf.trivial X).obj 2
        = Scheme.Modules.eulerCharBelow ℂ X
            ((Scheme.Modules.pullback e.hom).obj (InvertibleSheaf.trivial Y).obj) 2 :=
          Scheme.Modules.eulerCharBelow_congr ℂ
            (InvertibleSheaf.pullbackTrivialObjIso e.hom).symm 2
      _ = Scheme.Modules.eulerCharBelow ℂ Y (InvertibleSheaf.trivial Y).obj 2 :=
          e.hom.eulerCharBelow_pullback_of_isIso ℂ _ 2

/-- The sum over the components of a fiber of the Euler degrees of the pullbacks of `O(1)`
along the component maps composed with a map to the projective line equals the fiber Euler
degree. -/
@[blueprint "degree_sum"]
theorem sum_eulerDegree_eq_fiberEulerDegree {Y S' : Over B} [AlgebraicGeometry.IsAffine S'.left]
    [QuasiCompact S'.hom] [SmoothOfRelativeDimension 1 S'.hom]
    [AlgebraicGeometry.IsIntegral S'.left]
    (n : ℕ) (ξ' : Stack.MarkedMapObject Y.hom S'.hom n) (b : ComplexPoint S')
    (p : ComplexFiberParametrization Y n ξ' b)
    (φ : Over.mk (ξ'.of.obj.curve.toBase ≫ S'.hom) ⟶ P) :
    letI : (ℙ(Fin 2; B)).Over B := ⟨ProjectiveSpace.toBase (Fin 2) B⟩
    ∑ v : complexFiberComponents Y n ξ' b,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (((p.iso v).hom ≫
              ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                (p.component v)).ι ≫
              (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫
              pullback.fst ξ'.of.obj.curve.toBase b.left) ≫ φ.left)).obj projectiveLineO1)
      = HilbertGraph.fiberEulerDegree ξ'.of.obj.curve.toBase φ.left projectiveLineO1 ℂ
          b.left := by
  classical
  set D : Scheme := pullback ξ'.of.obj.curve.toBase b.left
  haveI : PrestableFamily (pullback.snd ξ'.of.obj.curve.toBase b.left) :=
    inferInstanceAs (PrestableFamily (pullback.snd ξ'.of.obj.curve.toBase b.left))
  letI : ℙ(Fin 2; B).Over B := ⟨ProjectiveSpace.toBase (Fin 2) B⟩
  letI : D.Over B := ⟨pullback.snd ξ'.of.obj.curve.toBase b.left⟩
  haveI : AlgebraicGeometry.IsReduced D :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_isReduced ξ'.of.obj.curve.toBase ℂ b.left
  have hnodal := nodal_euler_degree_sum_normalizations ℂ D (pullback.snd ξ'.of.obj.curve.toBase b.left)
    ((InvertibleSheaf.pullback (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left)).obj projectiveLineO1)
  have hfib : HilbertGraph.fiberEulerDegree ξ'.of.obj.curve.toBase φ.left projectiveLineO1 ℂ b.left =
      ((InvertibleSheaf.pullback (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left)).obj projectiveLineO1).eulerDegree ℂ := by
    simp only [HilbertGraph.fiberEulerDegree]
  rw [hfib]
  letI : Finite (irreducibleComponents D) := inferInstanceAs (Finite (complexFiberComponents Y n ξ' b))
  letI : ∀ v : irreducibleComponents D,
      (D.fromSpecResidueField v.property.1.genericPoint).normalization.Over B :=
    fun v => ⟨(D.fromSpecResidueField v.property.1.genericPoint).fromNormalization ≫
      pullback.snd ξ'.of.obj.curve.toBase b.left⟩
  calc (∑ v : complexFiberComponents Y n ξ' b,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (((p.iso v).hom ≫
              ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                (p.component v)).ι ≫
              (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫
              pullback.fst ξ'.of.obj.curve.toBase b.left) ≫ φ.left)).obj projectiveLineO1))
      = ∑ v ∈ @Finset.univ (irreducibleComponents D) (Fintype.ofFinite _),
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (D.fromSpecResidueField v.property.1.genericPoint).fromNormalization).obj
              ((InvertibleSheaf.pullback (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left)).obj
                projectiveLineO1)) := by
        apply Finset.sum_bij (fun v _ => v)
        · intro v _
          exact Finset.mem_univ v
        · intro v₁ _ v₂ _ h
          exact h
        · intro v _
          exact ⟨v, Finset.mem_univ v, rfl⟩
        · intro v _
          letI : ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
              (p.component v)).toScheme.Over B :=
            ⟨((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                (p.component v)).ι ≫
              (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫
              pullback.snd ξ'.of.obj.curve.toBase b.left⟩
          haveI : (p.iso v).hom.IsOver B := ⟨p.iso_over v⟩
          haveI : AlgebraicGeometry.IsReduced D := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_isReduced ξ'.of.obj.curve.toBase ℂ b.left
          haveI : QuasiCompact (Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
              (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)) :=
            generic_residue_field_coproduct_quasi_compact ℂ D (pullback.snd ξ'.of.obj.curve.toBase b.left)
          haveI : QuasiSeparated (Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
              (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)) :=
            generic_residue_field_coproduct_quasi_separated ℂ D (pullback.snd ξ'.of.obj.curve.toBase b.left)
          have hgen : ∀ x : genericPoints ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)),
              (genericPoints.equiv x).property.1.genericPoint = x.1 := by
            intro x
            exact ((genericPoints.equiv x).property.1.isGenericPoint_genericPoint
              (isClosed_of_mem_irreducibleComponents _ (genericPoints.equiv x).property)).eq
              (genericPoints.isGenericPoint x)
          have hkey : ∀ {y z : ((pullback ξ'.of.obj.curve.toBase b.left : Scheme))} (h : y = z),
              eqToHom (congrArg Spec (congrArg (fun t => (pullback ξ'.of.obj.curve.toBase b.left).residueField t) h.symm)) ≫
                (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField y =
              (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField z := by
            intro y z h
            cases h
            simp
          set θcop :=
            (Sigma.whiskerEquiv genericPoints.equiv
              (fun x => eqToIso (congrArg Spec (congrArg _ (hgen x)))) :
              (∐ fun x : genericPoints ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                Spec ((pullback ξ'.of.obj.curve.toBase b.left).residueField x.1)) ≅
              ∐ fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                Spec ((pullback ξ'.of.obj.curve.toBase b.left).residueField W.property.1.genericPoint))
          have hθcopdef : θcop =
            (Sigma.whiskerEquiv genericPoints.equiv
              (fun x => eqToIso (congrArg Spec (congrArg _ (hgen x)))) :
              (∐ fun x : genericPoints ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                Spec ((pullback ξ'.of.obj.curve.toBase b.left).residueField x.1)) ≅
              ∐ fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                Spec ((pullback ξ'.of.obj.curve.toBase b.left).residueField W.property.1.genericPoint)) := rfl
          have hθcopfac : θcop.hom ≫ Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
              (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint) =
              (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme := by
            apply Sigma.hom_ext
            intro x
            simp [hθcopdef, Scheme.ι_fromGenericPointScheme]
            exact hkey (hgen x)
          set θ := (⟨Scheme.Hom.normalizationMap _ _ θcop.hom hθcopfac,
             Scheme.Hom.normalizationMap _ _ θcop.inv (by
               calc θcop.inv ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme
                   = θcop.inv ≫ (θcop.hom ≫ Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                       (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)) := by
                     rw [hθcopfac]
                 _ = Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                       (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint) := by
                     simp),
             by simp [Scheme.Hom.normalizationMap_comp, Scheme.Hom.normalizationMap_id],
             by simp [Scheme.Hom.normalizationMap_comp, Scheme.Hom.normalizationMap_id]⟩ :
            ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization ≅
              (Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization))
          have hθdef : θ =
            ⟨Scheme.Hom.normalizationMap _ _ θcop.hom hθcopfac,
             Scheme.Hom.normalizationMap _ _ θcop.inv (by
               calc θcop.inv ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme
                   = θcop.inv ≫ (θcop.hom ≫ Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                       (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)) := by
                     rw [hθcopfac]
                 _ = Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                       (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint) := by
                     simp),
             by simp [Scheme.Hom.normalizationMap_comp, Scheme.Hom.normalizationMap_id],
             by simp [Scheme.Hom.normalizationMap_comp, Scheme.Hom.normalizationMap_id]⟩ := rfl
          set Z' := θ.hom.base '' (p.component v)
          have hZ'def : Z' = θ.hom.base '' (p.component v) := rfl
          set hθhomeo := (⟨⟨θ.hom.base, θ.inv.base, fun x => by
              have h := congrFun (congrArg (fun f => f.base) θ.hom_inv_id) x
              simpa [Scheme.Hom.comp_base] using h, fun y => by
              have h := congrFun (congrArg (fun f => f.base) θ.inv_hom_id) y
              simpa [Scheme.Hom.comp_base] using h⟩, θ.hom.continuous, θ.inv.continuous⟩ :
            ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization) ≃ₜ
              ((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization))
          have himage_mem : ∀ {X Y : Type 0} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
              {W : Set X}, W ∈ irreducibleComponents X → ⇑h '' W ∈ irreducibleComponents Y := by
            intro X Y _ _ h W hW
            obtain ⟨hWirr, hWmax⟩ := hW
            refine ⟨hWirr.image h h.continuous.continuousOn, fun Z hZ hsub => ?_⟩
            have hsub' : W ⊆ h.symm '' Z := by
              rw [h.image_symm]
              exact Set.image_subset_iff.mp hsub
            have heq : h.symm '' Z = W :=
              subset_antisymm (hWmax (hZ.image h.symm h.symm.continuous.continuousOn) hsub') hsub'
            rw [← heq, Set.image_image]
            intro a ha
            exact ⟨a, ha, h.right_inv a⟩
          have hZ'mem : Z' ∈ irreducibleComponents (Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
              (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization := by
            rw [hZ'def]
            exact himage_mem hθhomeo (p.component_mem v)
          have hclosure : closure ((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
              (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).fromNormalization '' Z') = v.1 := by
            rw [hZ'def, ← Set.image_comp]
            show closure ((θ.hom ≫ (Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
              (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).fromNormalization).base '' (p.component v)) = v.1
            rw [Scheme.Hom.normalizationMap_fromNormalization]
            exact p.closure_image v
          haveI : IsFinite (Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).fromNormalization := by
            convert normalization_finite_at_generic_residue_field_coproduct ℂ D (pullback.snd ξ'.of.obj.curve.toBase b.left)
          haveI : AlgebraicGeometry.IsLocallyNoetherian ((Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left) :=
            inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))
          haveI : CompactSpace ((Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left) :=
            inferInstanceAs (CompactSpace (Spec (CommRingCat.of ℂ)))
          haveI : AlgebraicGeometry.IsNoetherian (Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization := by
            have h1 : LocallyOfFiniteType ((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                  (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).fromNormalization ≫ pullback.snd ξ'.of.obj.curve.toBase b.left) := inferInstance
            exact { __ := LocallyOfFiniteType.isLocallyNoetherian ((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                    (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).fromNormalization ≫ pullback.snd ξ'.of.obj.curve.toBase b.left)
                    __ := QuasiCompact.compactSpace_of_compactSpace ((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                    (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).fromNormalization ≫ pullback.snd ξ'.of.obj.curve.toBase b.left) }
          obtain ⟨ψ, hψ⟩ := component_normalization_iso ℂ (pullback ξ'.of.obj.curve.toBase b.left) (pullback.snd ξ'.of.obj.curve.toBase b.left)
            v.1 v.2 Z' hZ'mem hclosure
          have hσrange : Set.range (((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
              (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ θ.inv) =
              Set.range ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι := by
            rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
            ext x
            simp only [Scheme.irreducibleComponentOpen, TopologicalSpace.Opens.coe_mk, Set.mem_compl_iff]
            constructor
            · rintro ⟨y, hy, rfl⟩
              intro hmem
              obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hmem
              obtain ⟨hWmem, hWne⟩ := hW
              apply hy
              refine ⟨θ.hom.base '' W, ⟨himage_mem hθhomeo hWmem, ?_⟩, ?_⟩
              · intro hcon
                apply hWne
                rw [hZ'def] at hcon
                show W = p.component v
                ext a
                constructor
                · intro ha
                  have hmem : θ.hom.base a ∈ θ.hom.base '' (p.component v) := by
                    rw [← hcon]
                    exact ⟨a, ha, rfl⟩
                  obtain ⟨b, hb, hba⟩ := hmem
                  exact (hθhomeo.injective hba) ▸ hb
                · intro ha
                  have hmem : θ.hom.base a ∈ θ.hom.base '' W := by
                    rw [hcon]
                    exact ⟨a, ha, rfl⟩
                  obtain ⟨b, hb, hba⟩ := hmem
                  exact (hθhomeo.injective hba) ▸ hb
              · exact ⟨θ.inv.base y, hxW, hθhomeo.right_inv y⟩
            · intro hx
              refine ⟨θ.hom.base x, ?_, hθhomeo.left_inv x⟩
              intro hmem
              obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hmem
              obtain ⟨hWmem, hWne⟩ := hW
              apply hx
              refine ⟨θ.inv.base '' W, ⟨himage_mem hθhomeo.symm hWmem, ?_⟩, ?_⟩
              · intro hcon
                apply hWne
                have hWeq : W = θ.hom.base '' (p.component v) := by
                  rw [← hcon, Set.image_image,
                    show (fun x => θ.hom.base (θ.inv.base x)) = id from funext hθhomeo.right_inv,
                    Set.image_id]
                rw [hWeq, ← hZ'def]
                exact Set.mem_singleton Z'
              · exact ⟨θ.hom.base x, hxW, hθhomeo.left_inv x⟩
          haveI : IsIso θ.inv := ⟨⟨θ.hom, θ.inv_hom_id, θ.hom_inv_id⟩⟩
          haveI : IsOpenImmersion θ.inv := IsOpenImmersion.of_isIso _
          haveI : IsOpenImmersion (((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) =>
                (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ θ.inv) :=
            IsOpenImmersion.comp _ _
          set σ :=
            IsOpenImmersion.isoOfRangeEq (((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ θ.inv) ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι hσrange
          have hσdef : σ =
            IsOpenImmersion.isoOfRangeEq (((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ θ.inv) ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι hσrange := rfl
          set ψ' := ψ ≪≫ σ
          have hψ'def2 : ψ' = ψ ≪≫ σ := rfl
          have hσfac : σ.hom ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι =
              ((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ θ.inv := by
            rw [hσdef]
            exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
          have hψ'fac : ψ'.hom ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization =
              ((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization := by
            calc ψ'.hom ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization
                = (ψ.hom ≫ σ.hom) ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization := by
                  rw [hψ'def2, Iso.trans_hom]
              _ = ψ.hom ≫ (σ.hom ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι) ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization :=
                  congrArg (· ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization) (Category.assoc ψ.hom σ.hom ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι)
              _ = ψ.hom ≫ (((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ θ.inv) ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization := by rw [hσfac]
              _ = ψ.hom ≫ ((((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ θ.inv) ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization) :=
                  Category.assoc ψ.hom (((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ θ.inv) (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization
              _ = ψ.hom ≫ (((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ (θ.inv ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization)) :=
                  congrArg (ψ.hom ≫ ·) (Category.assoc ((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι θ.inv (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization)
              _ = ψ.hom ≫ (((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ (Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).fromNormalization) :=
                  congrArg (fun meld => ψ.hom ≫ (((Sigma.desc (fun W : irreducibleComponents ((pullback ξ'.of.obj.curve.toBase b.left : Scheme)) => (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z').ι ≫ meld))
                    (Scheme.Hom.normalizationMap_fromNormalization _ _ _ _)
              _ = ((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization := by
                  rw [← Category.assoc]; exact hψ
          have e2 : ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                (p.component v)).ι ≫
              (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization =
              ψ'.inv ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization := by
            calc ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                    (p.component v)).ι ≫
                  (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization
                = ψ'.inv ≫ (ψ'.hom ≫
                    ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                      (p.component v)).ι ≫
                    (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization) := by
                  rw [← Category.assoc ψ'.inv ψ'.hom _, Iso.inv_hom_id, Category.id_comp]
              _ = ψ'.inv ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization :=
                  congrArg (ψ'.inv ≫ ·) hψ'fac
          letI : ((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).normalization.Over B :=
            ⟨((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization ≫ pullback.snd ξ'.of.obj.curve.toBase b.left⟩
          haveI : ψ'.inv.IsOver B := ⟨by
            calc ψ'.inv ≫ (((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization ≫
                  pullback.snd ξ'.of.obj.curve.toBase b.left)
                = (ψ'.inv ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization) ≫
                  pullback.snd ξ'.of.obj.curve.toBase b.left := (Category.assoc _ _ _).symm
              _ = (((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                    (p.component v)).ι ≫
                  (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization) ≫
                  pullback.snd ξ'.of.obj.curve.toBase b.left := by rw [← e2]
              _ = ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                    (p.component v)).ι ≫
                  (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫
                  pullback.snd ξ'.of.obj.curve.toBase b.left := Category.assoc _ _ _⟩
          let rest :=
            ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
              (p.component v)).ι ≫
              (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫
              pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left
          have hrestdef : rest =
            ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
              (p.component v)).ι ≫
              (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫
              pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left := rfl
          let g := (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint
          have hgdef : g = (pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint := rfl
          haveI : ψ'.symm.hom.IsOver B := ⟨by
            calc ψ'.symm.hom ≫ (((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization ≫ pullback.snd ξ'.of.obj.curve.toBase b.left)
                = (ψ'.symm.hom ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization) ≫ pullback.snd ξ'.of.obj.curve.toBase b.left := (Category.assoc _ _ _).symm
              _ = (((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization) ≫ pullback.snd ξ'.of.obj.curve.toBase b.left :=
                  congrArg (· ≫ pullback.snd ξ'.of.obj.curve.toBase b.left) e2.symm
              _ = ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι ≫ (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫ pullback.snd ξ'.of.obj.curve.toBase b.left := Category.assoc _ _ _⟩
          calc TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                  (((p.iso v).hom ≫
                    ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
                      (p.component v)).ι ≫
                    (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫
                    pullback.fst ξ'.of.obj.curve.toBase b.left) ≫ φ.left)).obj projectiveLineO1)
              = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                    ((p.iso v).hom ≫ rest)).obj projectiveLineO1) := by
                rw [hrestdef, Category.assoc (p.iso v).hom (((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι ≫ ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫ pullback.fst ξ'.of.obj.curve.toBase b.left)) φ.left, Category.assoc ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫ pullback.fst ξ'.of.obj.curve.toBase b.left) φ.left, Category.assoc (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization (pullback.fst ξ'.of.obj.curve.toBase b.left) φ.left]
            _ = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback rest).obj
                    projectiveLineO1) := by
                rw [← InvertibleSheaf.eulerDegree_congr ℂ
                  ((ObjectProperty.ι _).mapIso
                    ((InvertibleSheaf.pullbackComp (p.iso v).hom rest).app projectiveLineO1))]
                exact eulerDegree_pullback_of_isIso (p.iso v) _
            _ = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                    (ψ'.inv ≫ (g.fromNormalization ≫
                      (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left)))).obj
                    projectiveLineO1) := by
                rw [hrestdef, ← Category.assoc ((pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen (p.component v)).ι (pullback ξ'.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left), e2, Category.assoc ψ'.inv ((pullback ξ'.of.obj.curve.toBase b.left).fromSpecResidueField v.2.1.genericPoint).fromNormalization (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left)]
            _ = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                    (g.fromNormalization ≫
                      (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left))).obj
                    projectiveLineO1) := by
                rw [← InvertibleSheaf.eulerDegree_congr ℂ
                  ((ObjectProperty.ι _).mapIso
                    ((InvertibleSheaf.pullbackComp ψ'.inv
                      (g.fromNormalization ≫
                        (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left))).app
                        projectiveLineO1))]
                exact eulerDegree_pullback_of_isIso ψ'.symm _
            _ = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                    g.fromNormalization).obj
                    ((InvertibleSheaf.pullback (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left)).obj
                      projectiveLineO1)) :=
                (InvertibleSheaf.eulerDegree_congr ℂ
                  ((ObjectProperty.ι _).mapIso
                    ((InvertibleSheaf.pullbackComp g.fromNormalization
                      (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left)).app
                        projectiveLineO1))).symm
            _ = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
                  ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                    (D.fromSpecResidueField v.property.1.genericPoint).fromNormalization).obj
                    ((InvertibleSheaf.pullback (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left)).obj
                      projectiveLineO1)) := rfl
    _ = ((InvertibleSheaf.pullback (pullback.fst ξ'.of.obj.curve.toBase b.left ≫ φ.left)).obj
          projectiveLineO1).eulerDegree ℂ := hnodal.symm

end HodgeAtoms
