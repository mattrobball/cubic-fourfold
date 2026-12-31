module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.RegularSmooth.Stalk
public import TauCeti.Topology.PureDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph.api

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

noncomputable section

/-- Any two irreducible components of the connected nodal curve are joined by a finite
chain of adjacent vertices in its normalization dual incidence graph `dualGraph`. -/
@[blueprint "dual_graph_connected_path_connected"]
theorem dualGraphConnected_pathConnected
    (k : Type) [Field k] [IsAlgClosed k] (D : Scheme)
    (rho : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [IsReduced D] [IsProper rho]
    (hNonempty : Nonempty D)
    (hConnected : _root_.IsConnected (Set.univ : Set D))
    (hDim : TauCeti.IsPureDimensional 1 D)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      letI : Algebra k (D.presheaf.stalk x) :=
        AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x
      (Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries k)) ∨
        Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) k ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
              Set (MvPowerSeries (Fin 2) k)))))) :
    ∀ v w : irreducibleComponents D,
      Relation.ReflTransGen
        (HodgeAtoms.dualGraph k D rho
          (fun Z hZ => by
            simpa using TauCeti.isPureDimensional_iff.mp hDim Z hZ)
          (fun x hx _ A hA => by
            have hAlg : A = AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x := by
              rw [hA]
              apply Algebra.algebra_ext
              intro r
              change ((rho.stalkMap x).hom.comp
                ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom.comp
                  (algebraMap k (Localization.AtPrime (rho x).asIdeal)))) r =
                (@algebraMap k (D.presheaf.stalk x) _ _
                  (AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x)) r
              rw [AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebra]
              have hcomp :
                  CommRingCat.ofHom (algebraMap k (Localization.AtPrime (rho x).asIdeal)) ≫
                    (Spec.stalkIso (CommRingCat.of k) (rho x)).inv ≫ rho.stalkMap x =
                  (Scheme.ΓSpecIso (.of k)).inv ≫ rho.app ⊤ ≫
                    D.presheaf.germ (rho ⁻¹ᵁ ⊤) x trivial :=
                (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of k) (rho x)
                  (rho.stalkMap x)).trans
                  (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
                    (Scheme.Hom.germ_stalkMap rho ⊤ x trivial))
              exact congrArg (fun f => f.hom r) hcomp
            subst hAlg
            exact hCompleted x hx)).Adj v w := by
  let hDimension : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1 := fun Z hZ => by
    change topologicalKrullDim Z = 1
    exact (TauCeti.isPureDimensional_iff.mp hDim) Z hZ
  let hCompleted' : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [_hPrime : (rho x).asIdeal.IsPrime]
        [A : Algebra k (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (rho x).asIdeal)))) →
      (Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries k)) ∨
        Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) k ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
              Set (MvPowerSeries (Fin 2) k))))) := fun x hx => by
    intro _ A hA
    have hAlg : A = AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x := by
      rw [hA]
      apply Algebra.algebra_ext
      intro r
      change ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (rho x).asIdeal)))) r =
        (@algebraMap k (D.presheaf.stalk x) _ _
          (AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x)) r
      rw [AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebra]
      have hcomp :
          CommRingCat.ofHom (algebraMap k (Localization.AtPrime (rho x).asIdeal)) ≫
            (Spec.stalkIso (CommRingCat.of k) (rho x)).inv ≫ rho.stalkMap x =
          (Scheme.ΓSpecIso (.of k)).inv ≫ rho.app ⊤ ≫
            D.presheaf.germ (rho ⁻¹ᵁ ⊤) x trivial :=
        (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of k) (rho x)
          (rho.stalkMap x)).trans
          (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
            (Scheme.Hom.germ_stalkMap rho ⊤ x trivial))
      exact congrArg (fun f => f.hom r) hcomp
    subst hAlg
    exact hCompleted x hx
  let G := HodgeAtoms.dualGraph k D rho hDimension hCompleted'
  let hGeometry := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
    k D rho hDimension hCompleted'
  have hNodeComplement := hGeometry.2.2.1
  obtain ⟨hqc, hqs, hN, hFinite, hSurj, hBij, hIso, hOpenImm, hSmooth,
      hProperComponent, hClosedImm, hDisjoint, hUniqueNorm, hComponent⟩ :=
    hGeometry.2.2.2
  let g := Sigma.desc (fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint)
  letI : QuasiCompact g := hqc
  letI : QuasiSeparated g := hqs
  let N := Scheme.Hom.normalization g
  let nu := Scheme.Hom.fromNormalization g
  letI : IsNoetherian N := hN
  have hFiniteComponents : (irreducibleComponents N).Finite :=
    AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
  let componentOf : irreducibleComponents N → irreducibleComponents D := fun Z =>
    ⟨closure (nu '' (Z : Set N)), hBij.1 Z.property⟩
  letI : LocallyOfFiniteType rho := (isProper_iff rho).1 ‹IsProper rho› |>.2.2
  letI : IsLocallyNoetherian (Scheme.Spec.obj (op (CommRingCat.of k))) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of k)))
  letI : LocallyOfFinitePresentation rho :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hPaths : ∀ v w : irreducibleComponents D, Relation.ReflTransGen G.Adj v w := by
    intro v w
    by_contra hNot
    let R := Relation.ReflTransGen G.Adj v
    let Reach : Set (irreducibleComponents N) := {Z | R (componentOf Z)}
    let A := ⋃ Z ∈ Reach, nu '' (Z : Set N)
    let B := ⋃ Z ∈ Reachᶜ, nu '' (Z : Set N)
    have hFiniteSubtype : (Set.univ : Set (irreducibleComponents N)).Finite :=
      (hFiniteComponents.preimage Subtype.val_injective.injOn).subset (by simp)
    have hClosed (S : Set (irreducibleComponents N)) :
        IsClosed (⋃ Z ∈ S, nu '' (Z : Set N)) :=
      (hFiniteSubtype.subset (by simp)).isClosed_biUnion fun Z _ =>
        nu.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ Z.property)
    have hFiber (Z Z' : irreducibleComponents N) {b b' : N}
        (hb : b ∈ (Z : Set N)) (hb' : b' ∈ (Z' : Set N)) (hMap : nu b = nu b') :
        b = b' ∨ G.Adj (componentOf Z) (componentOf Z') := by
      classical
      by_cases hEq : b = b'
      · exact Or.inl hEq
      · right
        let x : D := nu b
        have hNotSmooth : x ∉ (rho.smoothLocus : Set D) := by
          intro hxSmooth
          have hbaseIso : IsIso (morphismRestrict nu rho.smoothLocus).base := inferInstance
          let e := asIso (morphismRestrict nu rho.smoothLocus).base
          have hbPre : b ∈ nu ⁻¹ᵁ rho.smoothLocus := by
            change nu b ∈ rho.smoothLocus
            exact hxSmooth
          have hb'Pre : b' ∈ nu ⁻¹ᵁ rho.smoothLocus := by
            change nu b' ∈ rho.smoothLocus
            rw [← hMap]
            exact hxSmooth
          let y := (⟨b, hbPre⟩ : (nu ⁻¹ᵁ rho.smoothLocus).toScheme)
          let y' := (⟨b', hb'Pre⟩ : (nu ⁻¹ᵁ rho.smoothLocus).toScheme)
          have hyVal : ((morphismRestrict nu rho.smoothLocus) y).val =
              ((morphismRestrict nu rho.smoothLocus) y').val := by
            calc
              ((morphismRestrict nu rho.smoothLocus) y).val = nu b := by
                simpa [y] using (morphismRestrict_base_coe nu rho.smoothLocus y)
              _ = nu b' := hMap
              _ = ((morphismRestrict nu rho.smoothLocus) y').val := by
                simpa [y'] using (morphismRestrict_base_coe nu rho.smoothLocus y').symm
          have hBaseEq : (morphismRestrict nu rho.smoothLocus).base y =
              (morphismRestrict nu rho.smoothLocus).base y' := Subtype.ext hyVal
          have hBaseEqE : e.hom y = e.hom y' := by
            change (morphismRestrict nu rho.smoothLocus).base y =
              (morphismRestrict nu rho.smoothLocus).base y'
            exact hBaseEq
          have hMiddle : e.inv (e.hom y) = e.inv (e.hom y') := by
            exact congrArg (fun z => e.inv z) hBaseEqE
          have hy : y = y' := by
            exact (CategoryTheory.Iso.hom_inv_id_apply e y).symm.trans
              (hMiddle.trans (CategoryTheory.Iso.hom_inv_id_apply e y'))
          exact hEq (congrArg Subtype.val hy)
        let nodes := Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D))
        have hRange : x ∈ nodes := by
          by_contra hx
          apply hNotSmooth
          have hxCompl : x ∈ nodesᶜ := by simpa using hx
          simpa [nodes, hNodeComplement] using hxCompl
        obtain ⟨q, hq⟩ := Set.mem_range.mp hRange
        have hbq : nu b = (q.1 : D) := by
          simpa [x] using hq.symm
        have hb'q : nu b' = (q.1 : D) := hMap.symm.trans hbq
        let branch :
            «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1 :=
          ⟨b, hbq⟩
        let branch' :
            «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1 :=
          ⟨b', hb'q⟩
        have hBranchPoint : branch.val = b := rfl
        have hBranchPoint' : branch'.val = b' := rfl
        have hBranchNe : branch ≠ branch' := by
          intro h
          apply hEq
          have hp : branch.val = branch'.val := congrArg Subtype.val h
          exact hBranchPoint.symm.trans (hp.trans hBranchPoint')
        have hLink : G.IsLink q (componentOf Z) (componentOf Z') := by
          rw [HodgeAtoms.dualGraph_isLink_iff]
          exact ⟨branch, branch', hBranchNe, Z, Z', Z.property, Z'.property,
            by simpa [hBranchPoint] using hb,
            by simpa [hBranchPoint'] using hb',
            by change (componentOf Z).1 = closure (nu '' (Z : Set N)); rfl,
            by change (componentOf Z').1 = closure (nu '' (Z' : Set N)); rfl⟩
        change ∃ e, G.IsLink e (componentOf Z) (componentOf Z')
        exact ⟨q, hLink⟩
    have hDisjoint (x : D) (hA : x ∈ A) (hB : x ∈ B) : False := by
      simp only [A, B, Set.mem_iUnion, Set.mem_image] at hA hB
      rcases hA with ⟨Z, hZR, b, hb, hbx⟩
      rcases hB with ⟨Z', hZ'R, b', hb', hbx'⟩
      change R (componentOf Z) at hZR
      change ¬ R (componentOf Z') at hZ'R
      rcases hFiber Z Z' hb hb' (hbx.trans hbx'.symm) with heq | hAdj
      · have hZZ' : Z = Z' := by
          apply Subtype.ext
          exact (hUniqueNorm b).unique ⟨Z.property, hb⟩ ⟨Z'.property, heq ▸ hb'⟩
        exact hZ'R (hZZ' ▸ hZR)
      · exact hZ'R (hZR.tail hAdj)
    have hCover (x : D) : x ∈ A ∪ B := by
      obtain ⟨b, rfl⟩ := hSurj x
      obtain ⟨Z, hZ, hbZ⟩ := (hUniqueNorm b).exists
      let Z' : irreducibleComponents N := ⟨Z, hZ⟩
      by_cases hR : R (componentOf Z')
      · exact Or.inl (Set.mem_biUnion hR ⟨b, hbZ, rfl⟩)
      · exact Or.inr (Set.mem_biUnion (by simpa [Reach] using hR) ⟨b, hbZ, rfl⟩)
    have hAB : A = Bᶜ := Set.ext fun x => ⟨
      fun hA hB => hDisjoint x hA hB,
      fun hB => (hCover x).resolve_right hB⟩
    have hClopen : IsClopen A := ⟨hClosed Reach, hAB ▸ (hClosed Reachᶜ).isOpen_compl⟩
    have hANonempty : A.Nonempty := by
      obtain ⟨Z, hZ, hZv⟩ := hBij.2.2 v.property
      let Z' : irreducibleComponents N := ⟨Z, hZ⟩
      have hCompEq : componentOf Z' = v := Subtype.ext hZv
      have hR : Z' ∈ Reach := by
        change R (componentOf Z')
        rw [hCompEq]
      obtain ⟨b, hb⟩ := Z'.property.1.1
      exact ⟨nu b, Set.mem_biUnion hR ⟨b, hb, rfl⟩⟩
    obtain ⟨Z, hZ, hZw⟩ := hBij.2.2 w.property
    let Z' : irreducibleComponents N := ⟨Z, hZ⟩
    have hCompEq : componentOf Z' = w := Subtype.ext hZw
    have hNotR : Z' ∈ Reachᶜ := by
      change ¬ R (componentOf Z')
      simpa [hCompEq] using (show ¬ R w from by
        intro h
        exact hNot h)
    obtain ⟨b, hb⟩ := Z'.property.1.1
    have hB : (nu b : D) ∈ B := Set.mem_biUnion hNotR ⟨b, hb, rfl⟩
    letI : ConnectedSpace D := connectedSpace_iff_univ.mpr hConnected
    rcases isClopen_iff.mp hClopen with hEmpty | hUniv
    · rcases hANonempty with ⟨x, hx⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hEmpty x hx).elim
    · exact hDisjoint (nu b) (hUniv ▸ Set.mem_univ _) hB
  exact hPaths

end

end HodgeAtoms
