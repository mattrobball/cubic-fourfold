module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.generatingSections_restrict_overMap
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_cover_sections_faithfully_flat.commring_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_cover_sections_faithfully_flat.commring_comap_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.affine_local_effectivity.finite_product_faithfully_flat
import StacksFrontier.AlgebraicGeometry.Spaces.DescentLocus.EpiIsoOfEqualRank
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Over an affine étale object, a finite locally free module has affine trivializations
whose rings together are faithfully flat. -/
@[blueprint "etale_affine_free_refinement"]
theorem etaleAffineFreeRefinement
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {H : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hH : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V) :
    let O := (structureSheafCommRing X.toSchPseudofunctor).obj
    ∃ (n : ℕ) (W : Fin n → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (f : ∀ i, W i ⟶ V),
      (RingHom.pi fun i => (O.map (f i).op).hom).FaithfullyFlat ∧
      ∀ i, IsAffineEtaleObject (W i) ∧
        Module.Finite (O.obj (op (W i))) (H.val.obj (op (W i))) ∧
        Module.Free (O.obj (op (W i))) (H.val.obj (op (W i))) := by
  classical
  obtain ⟨q, hqFree, hqFin⟩ := HodgeAtoms.exists_finite_local_bases
    (structureSheafCommRing X.toSchPseudofunctor) H hH
  set T : Over V := Over.mk (𝟙 V) with hT
  set Ssl : Sieve T := (Sieve.overEquiv T).symm (Sieve.ofObjects q.X V) with hSsldef
  have hSsl : Ssl ∈ ((etaleTopology X.toSchPseudofunctor).over V) T := by
    rw [GrothendieckTopology.mem_over_iff, hSsldef,
      OrderIso.apply_symm_apply]
    exact q.coversTop V
  obtain ⟨n, W', j', hcov', haff', hS'⟩ :=
    affineSlice_finiteAffineSubcover X hX V hV Ssl hSsl
  have hex : ∀ k, ∃ i, Nonempty ((W' k).left ⟶ q.X i) := by
    intro k
    have hk := (Sieve.overEquiv_symm_iff (Sieve.ofObjects q.X V) (j' k)).mp (by
      rw [← hSsldef]; exact hS' k)
    exact hk
  choose idx gk using hex
  have hσ : ∀ k, ∃ σ : (H.over ((W' k).left)).GeneratingSections,
      IsIso σ.π ∧ σ.IsFiniteType := by
    intro k
    obtain ⟨σ, _, -, hIso, hFin⟩ := HodgeAtoms.generatingSections_restrict_overMap
      (structureSheafCommRing X.toSchPseudofunctor) H (q.generators (idx k)) (gk k).some
    exact ⟨σ, hIso (hqFree.isIso (idx k)), hFin (hqFin.isFiniteType (idx k))⟩
  choose σk hσiso hσfin using hσ
  have hfree : ∀ k, Module.Finite ((structureSheafCommRing X.toSchPseudofunctor).obj.obj
        (op ((W' k).left))) (H.val.obj (op ((W' k).left))) ∧
      Module.Free ((structureSheafCommRing X.toSchPseudofunctor).obj.obj
        (op ((W' k).left))) (H.val.obj (op ((W' k).left))) := by
    intro k
    haveI : IsIso (σk k).π := hσiso k
    haveI : Finite (σk k).I := (hσfin k).finite
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (σk k).I
    obtain ⟨θ, -⟩ := Stacks.AlgebraicGeometry.SheafOfModules.exists_sectionsLinearEquiv_of_isIso_π
      (σk k) e
    let θk := θ ((W' k).left) (𝟙 ((W' k).left))
    exact ⟨Module.Finite.of_surjective θk.symm.toLinearMap θk.symm.surjective,
      Module.Free.of_basis ((Pi.basisFun _ (Fin m)).map θk.symm)⟩
  refine ⟨n, fun k => (W' k).left, fun k => (j' k).left, ?_,
    fun k => ⟨haff' k, (hfree k).1, (hfree k).2⟩⟩
  have hflat : ∀ k, (((structureSheafCommRing X.toSchPseudofunctor).obj.map
        (j' k).left.op).hom).Flat :=
    fun k => affineSlice_coverSections_commRing_flat X hX hV (haff' k) (j' k).left
  have hprime : ∀ p : PrimeSpectrum
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)),
      ∃ k, ∃ qq : PrimeSpectrum
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op ((W' k).left))),
        PrimeSpectrum.comap (((structureSheafCommRing X.toSchPseudofunctor).obj.map
          (j' k).left.op).hom) qq = p := by
    set O := (structureSheafCommRing X.toSchPseudofunctor).obj with hOdef
    obtain ⟨D, ιD, -, hDcov, hDmono, hDdisj⟩ :=
      affineSlice_finiteDisjointUnion X hX V n W' haff'
    have hDcovG : Sieve.ofArrows (fun k => (W' k).left) (fun k => (ιD k).left) ∈
        etaleTopology X.toSchPseudofunctor D.left := by
      have h := (GrothendieckTopology.mem_over_iff
        (J := etaleTopology X.toSchPseudofunctor) (Y := D)
        (Sieve.ofArrows W' ιD)).mp hDcov
      rwa [Sieve.overEquiv_ofArrows] at h
    have hcovD : Sieve.generate (Presieve.singleton (Over.mkIdTerminal.from D)) ∈
        ((etaleTopology X.toSchPseudofunctor).over V) (Over.mk (𝟙 V)) := by
      apply ((etaleTopology X.toSchPseudofunctor).over V).superset_covering _ hcov'
      intro Z g hg
      obtain ⟨k, hk, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ g).mp hg
      refine ⟨D, hk ≫ ιD k, Over.mkIdTerminal.from D, Presieve.singleton.mk, ?_⟩
      rw [Category.assoc]
      congr 1
      ext
      simp only [Over.comp_left, Over.mkIdTerminal_from_left]
      calc (ιD k).left ≫ D.hom = (W' k).hom := Over.w _
        _ = (j' k).left := by rw [← Over.w (j' k)]; simp
    have hsurjD := affineSlice_coverSections_commRing_comap_surjective
      X.toSchPseudofunctor V hV D hcovD
    let P : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1) :=
      O ⋙ forget CommRingCat
    have hP : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor) P :=
      (Presheaf.isSheaf_iff_isSheaf_forget (J := etaleTopology X.toSchPseudofunctor)
        (P' := O) (s := forget CommRingCat)).mp
        (structureSheafCommRing X.toSchPseudofunctor).property
    set SD : Sieve D.left := Sieve.ofArrows (fun k => (W' k).left)
      (fun k => (ιD k).left) with hSDdef
    have hsub : ∀ {Zc : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {k l : Fin n}
        (a : Zc ⟶ (W' k).left) (b : Zc ⟶ (W' l).left),
        a ≫ (ιD k).left = b ≫ (ιD l).left → k ≠ l →
        ∀ s t : P.obj (op Zc), s = t := by
      intro Zc k l a b hab hkl s t
      let Zsl : Over V := Over.mk (a ≫ (W' k).hom)
      let α : Zsl ⟶ W' k := Over.homMk a rfl
      let β : Zsl ⟶ W' l := Over.homMk b (by
        calc b ≫ (W' l).hom = b ≫ (ιD l).left ≫ D.hom := by rw [Over.w (ιD l)]
          _ = a ≫ (ιD k).left ≫ D.hom := by
              rw [← Category.assoc, ← Category.assoc, hab]
          _ = a ≫ (W' k).hom := by rw [Over.w (ιD k)])
      have hαβ : α ≫ ιD k = β ≫ ιD l := by
        ext
        exact hab
      have hbot : (⊥ : Sieve Zc) ∈ etaleTopology X.toSchPseudofunctor Zc := by
        have h := (GrothendieckTopology.mem_over_iff
          (J := etaleTopology X.toSchPseudofunctor) (Y := Zsl)
          (⊥ : Sieve Zsl)).mp (hDdisj k l α β hαβ hkl)
        have h2 : (⊥ : Sieve Zsl.left) ∈
            etaleTopology X.toSchPseudofunctor Zsl.left := by
          rwa [Sieve.overEquiv_bot] at h
        exact h2
      have hsh := hP.isSheafFor (⊥ : Sieve Zc) hbot
      obtain ⟨w, -, huniq⟩ := hsh (fun {_Y} f hf => False.elim hf) (by
        intro _ _ _ _ _ _ _ hf _ _
        exact False.elim hf)
      exact (huniq s (fun {_Y} f hf => False.elim hf)).trans
        (huniq t (fun {_Y} f hf => False.elim hf)).symm
    have hmonoEq : ∀ {Zc : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {k : Fin n}
        (a b : Zc ⟶ (W' k).left), a ≫ (ιD k).left = b ≫ (ιD k).left → a = b := by
      intro Zc k a b hab
      let Zsl : Over V := Over.mk (a ≫ (W' k).hom)
      let α : Zsl ⟶ W' k := Over.homMk a rfl
      let β : Zsl ⟶ W' k := Over.homMk b (by
        calc b ≫ (W' k).hom = b ≫ (ιD k).left ≫ D.hom := by rw [Over.w (ιD k)]
          _ = a ≫ (ιD k).left ≫ D.hom := by
              rw [← Category.assoc, ← Category.assoc, hab]
          _ = a ≫ (W' k).hom := by rw [Over.w (ιD k)])
      have hαβ : α = β := (cancel_mono (ιD k)).mp (by
        ext
        exact hab)
      exact congrArg Over.Hom.left hαβ
    have hcompatAux : ∀ {Zc : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        {k l : Fin n} (a : Zc ⟶ (W' k).left) (b : Zc ⟶ (W' l).left),
        a ≫ (ιD k).left = b ≫ (ιD l).left →
        ∀ t : ∀ k, O.obj (op ((W' k).left)),
          P.map a.op (t k) = P.map b.op (t l) := by
      intro Zc k l a b hab t
      by_cases hkl : k = l
      · subst hkl
        rw [hmonoEq a b hab]
      · exact hsub a b hab hkl _ _
    let Φ : O.obj (op D.left) →+* (∀ k, O.obj (op ((W' k).left))) :=
      RingHom.pi fun k => (O.map (ιD k).left.op).hom
    have hΦinj : Function.Injective Φ := by
      intro a b hab
      let fam : SD.arrows.FamilyOfElements P := fun {_Y} f _ => P.map f.op b
      have hcompat : fam.Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ _ _ hcomm
        show P.map g₁.op (P.map f₁.op b) = P.map g₂.op (P.map f₂.op b)
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hcomm]
      have hunique := hP.isSheafFor SD hDcovG fam hcompat
      have ha : fam.IsAmalgamation a := by
        intro Y f hf
        obtain ⟨k, hk, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ f).mp hf
        show P.map (hk ≫ (ιD k).left).op a = P.map (hk ≫ (ιD k).left).op b
        simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
        exact congrArg (P.map hk.op) (congrFun hab k)
      have hb : fam.IsAmalgamation b := fun Y f _ => rfl
      exact hunique.unique ha hb
    have hΦsurj : Function.Surjective Φ := by
      intro t
      have hfact : ∀ {Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (f : Y ⟶ D.left) (hf : SD.arrows f),
          ∃ k, ∃ h : Y ⟶ (W' k).left, h ≫ (ιD k).left = f := by
        intro Y f hf
        obtain ⟨k, hk, hkf⟩ := (Sieve.mem_ofArrows_iff _ _ f).mp hf
        exact ⟨k, hk, hkf.symm⟩
      let kof : ∀ {Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (f : Y ⟶ D.left), SD.arrows f → Fin n :=
        fun f hf => (hfact f hf).choose
      let hof : ∀ {Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (f : Y ⟶ D.left) (hf : SD.arrows f), Y ⟶ (W' (kof f hf)).left :=
        fun f hf => (hfact f hf).choose_spec.choose
      have hofeq : ∀ {Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (f : Y ⟶ D.left) (hf : SD.arrows f),
          hof f hf ≫ (ιD (kof f hf)).left = f :=
        fun f hf => (hfact f hf).choose_spec.choose_spec
      let fam : SD.arrows.FamilyOfElements P :=
        fun {_Y} f hf => P.map (hof f hf).op (t (kof f hf))
      have hcompat : fam.Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
        have key : (g₁ ≫ hof f₁ hf₁) ≫ (ιD (kof f₁ hf₁)).left =
            (g₂ ≫ hof f₂ hf₂) ≫ (ιD (kof f₂ hf₂)).left := by
          calc (g₁ ≫ hof f₁ hf₁) ≫ (ιD (kof f₁ hf₁)).left = g₁ ≫ f₁ := by
                rw [Category.assoc, hofeq f₁ hf₁]
            _ = g₂ ≫ f₂ := hcomm
            _ = (g₂ ≫ hof f₂ hf₂) ≫ (ιD (kof f₂ hf₂)).left := by
                rw [Category.assoc, hofeq f₂ hf₂]
        show P.map g₁.op (P.map (hof f₁ hf₁).op (t (kof f₁ hf₁))) =
          P.map g₂.op (P.map (hof f₂ hf₂).op (t (kof f₂ hf₂)))
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        exact hcompatAux _ _ key t
      obtain ⟨s0, hs0, -⟩ := hP.isSheafFor SD hDcovG fam hcompat
      refine ⟨s0, ?_⟩
      funext k
      have hk : P.map (ιD k).left.op s0 =
          P.map (hof (ιD k).left (Sieve.ofArrows_mk _ _ k)).op
            (t (kof (ιD k).left (Sieve.ofArrows_mk _ _ k))) :=
        hs0 (ιD k).left (Sieve.ofArrows_mk _ _ k)
      show P.map (ιD k).left.op s0 = t k
      rw [hk]
      calc P.map (hof (ιD k).left (Sieve.ofArrows_mk _ _ k)).op
            (t (kof (ιD k).left (Sieve.ofArrows_mk _ _ k)))
          = P.map (𝟙 ((W' k).left)).op (t k) :=
            hcompatAux (hof (ιD k).left (Sieve.ofArrows_mk _ _ k)) (𝟙 ((W' k).left))
              (by rw [hofeq _ (Sieve.ofArrows_mk _ _ k)]; simp) t
        _ = t k := by simp
    let Φe : O.obj (op D.left) ≃+* (∀ k, O.obj (op ((W' k).left))) :=
      RingEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩
    intro p
    obtain ⟨qD, hqD⟩ := hsurjD p
    obtain ⟨k, qk, hqk⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
      (PrimeSpectrum.comap Φe.symm.toRingHom qD)
    refine ⟨k, qk, ?_⟩
    have heval : (Pi.evalRingHom (fun k => O.obj (op ((W' k).left))) k).comp Φ =
        (O.map (ιD k).left.op).hom := by
      ext a
      rfl
    have hfk : (O.map (j' k).left.op).hom =
        ((O.map (ιD k).left.op).hom).comp ((O.map D.hom.op).hom) := by
      have hcomp : (j' k).left = (ιD k).left ≫ D.hom := by
        calc (j' k).left = (W' k).hom := by
              rw [← Over.w (j' k)]; simp
          _ = (ιD k).left ≫ D.hom := (Over.w (ιD k)).symm
      rw [hcomp, op_comp, Functor.map_comp, CommRingCat.hom_comp]
    calc PrimeSpectrum.comap (O.map (j' k).left.op).hom qk
        = PrimeSpectrum.comap (O.map D.hom.op).hom
            (PrimeSpectrum.comap (O.map (ιD k).left.op).hom qk) := by
          rw [hfk, PrimeSpectrum.comap_comp_apply]
      _ = PrimeSpectrum.comap (O.map D.hom.op).hom qD := by
          congr 1
          have hid : Φe.symm.toRingHom.comp Φ = RingHom.id _ := by
            ext a
            show Φe.symm (Φe a) = a
            exact Φe.symm_apply_apply a
          rw [← heval, PrimeSpectrum.comap_comp_apply, hqk,
            ← PrimeSpectrum.comap_comp_apply, hid, PrimeSpectrum.comap_id]
      _ = p := by
          simpa only [hOdef, Over.mkIdTerminal_from_left] using hqD
  letI : ∀ k, Algebra ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op ((W' k).left))) :=
    fun k => (((structureSheafCommRing X.toSchPseudofunctor).obj.map
      (j' k).left.op).hom).toAlgebra
  have hprime' : ∀ p : PrimeSpectrum
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)),
      ∃ i, ∃ q : PrimeSpectrum
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op ((W' i).left))),
        PrimeSpectrum.comap (algebraMap
          ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))
          ((structureSheafCommRing X.toSchPseudofunctor).obj.obj
            (op ((W' i).left)))) q = p := by
    intro p
    obtain ⟨k, qk, hk⟩ := hprime p
    refine ⟨k, qk, ?_⟩
    show PrimeSpectrum.comap
      (((structureSheafCommRing X.toSchPseudofunctor).obj.map (j' k).left.op).hom) qk = p
    exact hk
  have hff := finite_product_faithfully_flat
    ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)) (Fin n)
    (fun k => (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op ((W' k).left)))
    (fun k => by
      show (((structureSheafCommRing X.toSchPseudofunctor).obj.map
        (j' k).left.op).hom).Flat
      exact hflat k) hprime'
  exact hff

end HodgeAtoms.Stack
