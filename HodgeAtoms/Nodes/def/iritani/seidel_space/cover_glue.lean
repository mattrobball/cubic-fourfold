module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.seidel_space.open_embedding_gluing
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_glue
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_map_eq
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

variable {ι X U V W : Type} [Finite ι] [TopologicalSpace X] [MulAction (ι → ℂˣ) X]
  [ContinuousSMul (ι → ℂˣ) X] [TopologicalSpace U] [MulAction (ι → ℂˣ) U]
  [ContinuousSMul (ι → ℂˣ) U] [TopologicalSpace V] [MulAction (ι → ℂˣ) V]
  [ContinuousSMul (ι → ℂˣ) V] [TopologicalSpace W] [MulAction (ι → ℂˣ) W]
  [ContinuousSMul (ι → ℂˣ) W]

/-- An equivariant open embedding induces open embeddings of the finite torus Borel models. -/
@[blueprint "torus_borel_descend_open_embedding"]
theorem torusBorelDescend_isOpenEmbedding (f : C(U, X))
    (hf : ∀ (t : ι → ℂˣ) (u : U), f (t • u) = t • f u) (hfe : Topology.IsOpenEmbedding ⇑f)
    (m : ℕ) :
    Topology.IsOpenEmbedding ⇑(torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
      (ContinuousMap.id _) (fun _ _ => rfl) f hf).hom := by
  haveI : ContinuousSMul (ι → ℂˣ) (TorusVectors ι m) := torusBorelContinuousSMul_torusVectors ι m
  have heq : ⇑(torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
      (ContinuousMap.id _) (fun _ _ => rfl) f hf).hom =
      TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι m) ⇑f hf := by
    ext p
    induction p using TauCeti.BalancedProduct.ind with
    | h v u =>
      exact (torusBorelDescend_mk (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _) (fun _ _ => rfl)
        f hf v u).trans (TauCeti.BalancedProduct.mapRight_mk ⇑f _ v u).symm
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (map_continuous _) ?_ ?_
  · intro x y
    induction x using TauCeti.BalancedProduct.ind generalizing y with
    | h v u =>
      induction y using TauCeti.BalancedProduct.ind with
      | h v' u' =>
        intro hxy
        have hxy' := ((torusBorelDescend_mk (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) f hf v u).symm.trans hxy).trans
          (torusBorelDescend_mk (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
            (fun _ _ => rfl) f hf v' u')
        obtain ⟨t, ht1, ht2⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hxy'
        exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
          ⟨t, ht1, hfe.injective ((hf t u').trans ht2)⟩
  · rw [heq]
    exact TauCeti.BalancedProduct.isOpenMap_mapRight ⇑f _ hfe.isOpenMap

/-- Gluing of torus Borel classes along an equivariant open cover. Let `f : U → X` and `g : V → X`
be equivariant open embeddings covering `X`, whose images meet exactly in the image of `W`. If all
classes of low degree on the finite models of `W` extend to those of `U`, then two torus Borel
classes on `U` and `V` agreeing on `W` come from exactly one class on `X`. -/
@[blueprint "torus_borel_exists_unique_of_cover"]
theorem torusBorelCohomology_existsUnique_of_cover
    (f : C(U, X)) (hf : ∀ (t : ι → ℂˣ) (u : U), f (t • u) = t • f u)
    (g : C(V, X)) (hg : ∀ (t : ι → ℂˣ) (v : V), g (t • v) = t • g v)
    (p : C(W, U)) (hp : ∀ (t : ι → ℂˣ) (w : W), p (t • w) = t • p w)
    (q : C(W, V)) (hq : ∀ (t : ι → ℂˣ) (w : W), q (t • w) = t • q w)
    (hfe : Topology.IsOpenEmbedding ⇑f) (hge : Topology.IsOpenEmbedding ⇑g)
    (hpe : Topology.IsOpenEmbedding ⇑p) (hcomm : ∀ w, f (p w) = g (q w))
    (hcover : ∀ x, (∃ u, f u = x) ∨ ∃ v, g v = x)
    (hinter : ∀ u v, f u = g v → ∃ w, p w = u)
    (hsurj : ∀ m j, j ≤ 2 * m →
      ∀ w : ↥((torusBorelApproximation ι W m).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j),
        ∃ u : ↥((torusBorelApproximation ι U m).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j),
          (TopCat.singularCohomologyMap (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
            (ContinuousMap.id _) (fun _ _ => rfl) p hp) j).hom u = w)
    (α : torusBorelCohomology ι U) (β : torusBorelCohomology ι V)
    (hagree : torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id p hp α =
      torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id q hq β) :
    ∃! c : torusBorelCohomology ι X,
      torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id f hf c = α ∧
        torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id g hg c = β := by
  refine torusBorelCohomology_existsUnique_of_stage f hf g hg α β fun m d hd => ?_
  have hpfmk : ∀ (v : TorusVectors ι m) (w : W),
      (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) p hp ≫
        torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) f hf).hom (TauCeti.BalancedProduct.mk (ι → ℂˣ) v w) =
      TauCeti.BalancedProduct.mk (ι → ℂˣ) v (f (p w)) := fun v w =>
    torusBorelDescend_comp_mk (MonoidHom.id (ι → ℂˣ)) (MonoidHom.id (ι → ℂˣ))
      (ContinuousMap.id _) (fun _ _ => rfl) (ContinuousMap.id _) (fun _ _ => rfl) p hp f hf v w
  have hqgmk : ∀ (v : TorusVectors ι m) (w : W),
      (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) q hq ≫
        torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) g hg).hom (TauCeti.BalancedProduct.mk (ι → ℂˣ) v w) =
      TauCeti.BalancedProduct.mk (ι → ℂˣ) v (g (q w)) := fun v w =>
    torusBorelDescend_comp_mk (MonoidHom.id (ι → ℂˣ)) (MonoidHom.id (ι → ℂˣ))
      (ContinuousMap.id _) (fun _ _ => rfl) (ContinuousMap.id _) (fun _ _ => rfl) q hq g hg v w
  have hfmk : ∀ (v : TorusVectors ι m) (u : U),
      (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) f hf).hom (TauCeti.BalancedProduct.mk (ι → ℂˣ) v u) =
      TauCeti.BalancedProduct.mk (ι → ℂˣ) v (f u) := fun v u =>
    torusBorelDescend_mk (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _) (fun _ _ => rfl) f hf v u
  have hgmk : ∀ (v : TorusVectors ι m) (u : V),
      (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) g hg).hom (TauCeti.BalancedProduct.mk (ι → ℂˣ) v u) =
      TauCeti.BalancedProduct.mk (ι → ℂˣ) v (g u) := fun v u =>
    torusBorelDescend_mk (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _) (fun _ _ => rfl) g hg v u
  have hsq : torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) p hp ≫
        torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) f hf =
      torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) q hq ≫
        torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) g hg := by
    refine TopCat.hom_ext (ContinuousMap.ext fun x => ?_)
    induction x using TauCeti.BalancedProduct.ind with
    | h v w => exact (hpfmk v w).trans ((congrArg _ (hcomm w)).trans (hqgmk v w).symm)
  refine existsUnique_singularCohomology_of_openEmbeddings _ _
    (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
      (fun _ _ => rfl) p hp)
    (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
      (fun _ _ => rfl) q hq)
    (torusBorelDescend_isOpenEmbedding f hf hfe m) (torusBorelDescend_isOpenEmbedding g hg hge m)
    ((torusBorelDescend_isOpenEmbedding f hf hfe m).comp
      (torusBorelDescend_isOpenEmbedding p hp hpe m))
    hsq ?_ ?_ d (fun j hj => hsurj m j (by omega)) _ _ ?_
  · refine Set.eq_univ_of_forall fun x => ?_
    induction x using TauCeti.BalancedProduct.ind with
    | h v x =>
      rcases hcover x with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact Or.inl ⟨_, hfmk v u⟩
      · exact Or.inr ⟨_, hgmk v u⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨_, (ConcreteCategory.congr_hom hsq x).symm⟩⟩
    · rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      induction x using TauCeti.BalancedProduct.ind with
      | h v u =>
        induction y using TauCeti.BalancedProduct.ind with
        | h v' u' =>
          have hy' := ((hfmk v u).symm.trans hy.symm).trans (hgmk v' u')
          obtain ⟨t, -, ht2⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hy'
          obtain ⟨w, hw⟩ := hinter u (t • u') (ht2.symm.trans (hg t u').symm)
          exact ⟨TauCeti.BalancedProduct.mk (ι → ℂˣ) v w,
            (hpfmk v w).trans ((congrArg (fun z => TauCeti.BalancedProduct.mk (ι → ℂˣ) v (f z))
              hw).trans (hfmk v u).symm)⟩
  · rw [← torusBorelPullback_id_stage_apply p hp α m hd,
      ← torusBorelPullback_id_stage_apply q hq β m hd, hagree]

end HodgeAtoms
