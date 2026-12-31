module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Fibers
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Once the component maps descend to the glued source family, their agreement on the generic
normalization identifies the base-changed map with the prescribed generic prestable map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.component_maps_generic_iso"]
theorem componentMapsGenericIso {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (sR : Spec (.of R) ⟶ S)
    {n : ℕ} {m : ℕ}
    (G : PrestableMap (pullback.snd sY
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) n)
    (ν : Fin m → (projectiveLine K ⟶ G.curve.total))
    (N : Fin m → TauCeti.Model R K (projectiveLine K)
      (projectiveLine K ↘ Spec (.of K)))
    [∀ i, (N i).IsProper]
    (g : ∀ i, (N i).total ⟶ Y) (hg : ∀ i, g i ≫ sY = (N i).toBase ≫ sR)
    (hgen : ∀ i, (N i).genericι ≫ g i =
      ν i ≫ G.map ≫ pullback.fst sY
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
    (P : PointedPrestableFamily (Spec (.of R)) n)
    (ι : ∀ i, (N i).total ⟶ P.total)
    (e : P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅ G.curve)
    (ιK : ∀ i, projectiveLine K ⟶
      (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).total)
    (hιgeneric : ∀ i, (N i).genericι ≫ ι i =
      ιK i ≫ TauCeti.genericFiberι R K P.toBase)
    (hιC : ∀ i, ιK i ≫ e.hom.hom = ν i)
    (hdetect : ∀ (Z : Scheme.{u}) (f₁ f₂ : G.curve.total ⟶ Z),
      (∀ i, ν i ≫ f₁ = ν i ≫ f₂) → f₁ = f₂)
    (φ : P.total ⟶ pullback sY sR)
    (hφ : φ ≫ pullback.snd sY sR = P.toBase)
    (hfactor : ∀ i, ι i ≫ φ =
      pullback.lift (g i) (N i).toBase (hg i)) :
    let f : Spec (.of K) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R K))
    Nonempty ((({ curve := P, map := φ, w := hφ } :
      PrestableMap (pullback.snd sY sR) n).pullback f).postcomp
        (pullbackLeftPullbackSndIso sY sR f).hom
        (pullbackLeftPullbackSndIso_hom_snd sY sR f) ≅ G) := by
  show Nonempty (((( { curve := P, map := φ, w := hφ } :
      PrestableMap (pullback.snd sY sR) n).pullback
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).postcomp
        (pullbackLeftPullbackSndIso sY sR
          (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom
        (pullbackLeftPullbackSndIso_hom_snd sY sR
          (Spec.map (CommRingCat.ofHom (algebraMap R K))))) ≅ G)
  set F0 : PrestableMap (pullback.snd (pullback.snd sY sR)
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) n :=
    (({ curve := P, map := φ, w := hφ } :
      PrestableMap (pullback.snd sY sR) n).pullback
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) with hF0
  set F' : PrestableMap (pullback.snd sY
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) n :=
    F0.postcomp (pullbackLeftPullbackSndIso sY sR
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom
      (pullbackLeftPullbackSndIso_hom_snd sY sR
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) with hF'
  have hmapfst : F0.map ≫ pullback.fst (pullback.snd sY sR)
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      pullback.fst P.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ φ :=
    Limits.pullback.lift_fst _ _ _
  have hmapsnd : F0.map ≫ pullback.snd (pullback.snd sY sR)
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      pullback.snd P.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    Limits.pullback.lift_snd _ _ _
  have hmapfstA : ∀ {Z : Scheme.{u}} (h : pullback sY sR ⟶ Z),
      F0.map ≫ pullback.fst (pullback.snd sY sR)
          (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ h =
        pullback.fst P.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫
          φ ≫ h := by
    intro Z h
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) hmapfst).trans (Category.assoc _ _ _))
  have hιfst : ∀ i, ιK i ≫
      pullback.fst P.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      (N i).genericι ≫ ι i :=
    fun i => (hιgeneric i).symm
  have hιfstA : ∀ i {Z : Scheme.{u}} (h : P.total ⟶ Z),
      ιK i ≫ pullback.fst P.toBase
          (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ h =
        (N i).genericι ≫ ι i ≫ h := by
    intro i Z h
    calc ιK i ≫ pullback.fst P.toBase
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ h
        = (ιK i ≫ pullback.fst P.toBase
            (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ≫ h :=
          (Category.assoc _ _ _).symm
      _ = ((N i).genericι ≫ ι i) ≫ h := congrArg (· ≫ h) (hιfst i)
      _ = (N i).genericι ≫ ι i ≫ h := Category.assoc _ _ _
  have hfactorA : ∀ i {Z : Scheme.{u}} (h : pullback sY sR ⟶ Z),
      ι i ≫ φ ≫ h = pullback.lift (g i) (N i).toBase (hg i) ≫ h := by
    intro i Z h
    rw [← Category.assoc, hfactor i]
  have hGw : G.map ≫ pullback.snd sY
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) = G.curve.toBase :=
    G.w
  have hfstL : ∀ i, (ν i ≫ G.map) ≫ pullback.fst sY
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) =
      (N i).genericι ≫ g i :=
    fun i => (Category.assoc _ _ _).trans (hgen i).symm
  have hfstR : ∀ i, (ιK i ≫ F'.map) ≫ pullback.fst sY
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) =
      (N i).genericι ≫ g i := by
    intro i
    calc (ιK i ≫ F'.map) ≫ pullback.fst sY
            (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
        = ιK i ≫ (F'.map ≫ pullback.fst sY
            (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) :=
          Category.assoc _ _ _
      _ = ιK i ≫ (F0.map ≫ (pullbackLeftPullbackSndIso sY sR
              (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom ≫
            pullback.fst sY
              (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) :=
          congrArg (fun t => ιK i ≫ t)
            ((congrArg (· ≫ pullback.fst sY
                (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
              (PrestableMap.postcomp_map F0
                (pullbackLeftPullbackSndIso sY sR
                  (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom
                (pullbackLeftPullbackSndIso_hom_snd sY sR
                  (Spec.map (CommRingCat.ofHom (algebraMap R K)))))).trans
              (Category.assoc _ _ _))
      _ = ιK i ≫ (F0.map ≫ (pullback.fst (pullback.snd sY sR)
              (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫
            pullback.fst sY sR)) :=
          congrArg (fun t => ιK i ≫ F0.map ≫ t)
            (pullbackLeftPullbackSndIso_hom_fst sY sR _)
      _ = ιK i ≫ (pullback.fst P.toBase
              (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ φ ≫
            pullback.fst sY sR) :=
          congrArg (fun t => ιK i ≫ t) (hmapfstA _)
      _ = (N i).genericι ≫ ι i ≫ φ ≫ pullback.fst sY sR :=
          hιfstA i _
      _ = (N i).genericι ≫ (pullback.lift (g i) (N i).toBase (hg i) ≫
            pullback.fst sY sR) :=
          congrArg ((N i).genericι ≫ ·) (hfactorA i _)
      _ = (N i).genericι ≫ g i := by
          rw [Limits.pullback.lift_fst]
  have hsndL : ∀ i, (ν i ≫ G.map) ≫ pullback.snd sY
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) =
      ιK i ≫ pullback.snd P.toBase
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    intro i
    calc (ν i ≫ G.map) ≫ pullback.snd sY
            (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
        = ν i ≫ G.curve.toBase := by rw [Category.assoc, hGw]
      _ = (ιK i ≫ e.hom.hom) ≫ G.curve.toBase := by rw [hιC i]
      _ = ιK i ≫ (e.hom.hom ≫ G.curve.toBase) := Category.assoc _ _ _
      _ = ιK i ≫ pullback.snd P.toBase
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
          rw [e.hom.hom_comp_toBase, PointedPrestableFamily.pullback_toBase]
  have hsndR : ∀ i, (ιK i ≫ F'.map) ≫ pullback.snd sY
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) =
      ιK i ≫ pullback.snd P.toBase
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    intro i
    calc (ιK i ≫ F'.map) ≫ pullback.snd sY
            (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
        = ιK i ≫ (F'.map ≫ pullback.snd sY
            (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) :=
          Category.assoc _ _ _
      _ = ιK i ≫ (F0.map ≫ (pullbackLeftPullbackSndIso sY sR
              (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom ≫
            pullback.snd sY
              (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) :=
          congrArg (fun t => ιK i ≫ t)
            ((congrArg (· ≫ pullback.snd sY
                (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
              (PrestableMap.postcomp_map F0
                (pullbackLeftPullbackSndIso sY sR
                  (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom
                (pullbackLeftPullbackSndIso_hom_snd sY sR
                  (Spec.map (CommRingCat.ofHom (algebraMap R K)))))).trans
              (Category.assoc _ _ _))
      _ = ιK i ≫ (F0.map ≫ pullback.snd (pullback.snd sY sR)
              (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :=
          congrArg (fun t => ιK i ≫ F0.map ≫ t)
            (pullbackLeftPullbackSndIso_hom_snd sY sR _)
      _ = ιK i ≫ pullback.snd P.toBase
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
          congrArg (fun t => ιK i ≫ t) hmapsnd
  have hkey : ∀ i, ν i ≫ G.map = ιK i ≫ F'.map := by
    intro i
    apply pullback.hom_ext
    · rw [hfstL i, hfstR i]
    · rw [hsndL i, hsndR i]
  have hhom_inv : e.hom.hom ≫ e.inv.hom = 𝟙 (P.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).total := by
    rw [← PointedPrestableFamily.comp_hom, e.hom_inv_id,
      PointedPrestableFamily.id_hom]
  have hGmap : G.map = e.inv.hom ≫ F'.map := by
    apply hdetect
    intro i
    have hνinv : ν i ≫ e.inv.hom = ιK i := by
      rw [← hιC i, Category.assoc, hhom_inv, Category.comp_id]
    calc ν i ≫ G.map = ιK i ≫ F'.map := hkey i
      _ = ν i ≫ e.inv.hom ≫ F'.map := by
        rw [← hνinv]
        exact Category.assoc _ _ _
      _ = ν i ≫ (e.inv.hom ≫ F'.map) := (Category.assoc _ _ _).symm
  have he : e.hom.hom ≫ G.map = F'.map :=
    (congrArg (fun t => e.hom.hom ≫ t) hGmap).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F'.map) hhom_inv).trans (Category.id_comp _)))
  exact ⟨PrestableMap.isoMk e he⟩

end HodgeAtoms.Stack
