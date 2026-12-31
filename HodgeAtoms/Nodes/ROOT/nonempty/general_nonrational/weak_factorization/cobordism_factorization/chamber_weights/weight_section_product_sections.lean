module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import Mathlib.AlgebraicGeometry.Pullbacks
public import StacksFrontier.AlgebraicGeometry.Segre.ChartAffine

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- The inverse image of an affine open under the second projection from the product of the
rank-one torus group scheme with `X` is affine. -/
@[blueprint "weight_section_product_affine"]
theorem isAffineOpen_snd_preimage {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R])
    [ModObj (G[R]) (Over.mk p)] (W : X.AffineZariskiSite) :
    IsAffineOpen (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens) := by
  haveI : IsAffine (G[R]).left := by
    rw [TauCeti.DiagonalizableGroup.groupScheme_X_left R
      (TauCeti.SplitTorus.characterGroup (Fin 1))]
    infer_instance
  have h := Stacks.AlgebraicGeometry.isAffineOpen_pullback_inf (G[R]).hom p
    (U := ⊤) (isAffineOpen_top _) (V := W.toOpens) W.property
  simpa using h

/-- The scheme isomorphism between the pullback of the two structure maps to `Spec R`: the
product of the torus group scheme with an affine chart, identified with a tensor product of
affine schemes. -/
@[blueprint "weight_section_product_scheme_iso"]
theorem productSchemeIso_exists {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R])
    [ModObj (G[R]) (Over.mk p)] (W : X.AffineZariskiSite) :
    letI : Algebra R Γ(X, W.toOpens) :=
      RingHom.toAlgebra (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
        (op W.toOpens)).hom)
    ∃ iso : Spec (CommRingCat.of (Γ(X, W.toOpens) ⊗[R]
          MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) ≅
        (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).toScheme,
      (iso.inv ≫ Spec.map (CommRingCat.ofHom
          Algebra.TensorProduct.includeLeftRingHom)) ≫ W.property.isoSpec.inv =
        (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ∣_ W.toOpens) ∧
      (iso.inv ≫ Spec.map (CommRingCat.ofHom
          (↑(Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, W.toOpens))
            (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :
            MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) →+*
              Γ(X, W.toOpens) ⊗[R]
                MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))) ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm =
        (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) ⁻¹ᵁ W.toOpens).ι ≫
          (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))) := by
  classical
  letI : Algebra R Γ(X, W.toOpens) :=
    RingHom.toAlgebra (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
      (op W.toOpens)).hom)
  set q := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) with hqdef
  set π := (Over.forget (S[R])).map (fst (G[R]) (Over.mk p)) with hπdef
  have hG : (G[R]).left = Spec (CommRingCat.of
      (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left R
      (TauCeti.SplitTorus.characterGroup (Fin 1))
  have hcompatH : (G[R]).hom ≫ 𝟙 (S[R]) =
      (eqToIso hG).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R
        (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))) := by
    have hdef := TauCeti.DiagonalizableGroup.groupScheme_def R
      (TauCeti.SplitTorus.characterGroup (Fin 1))
    have htrans := Eq.ndrec (motive := fun (K : Grp (Over (S[R]))) ↦
        ∀ hK : K = (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing R (TauCeti.SplitTorus.characterGroup (Fin 1))).obj), (Grp.X K).hom =
          eqToHom ((congrArg (fun J : Grp (Over (S[R])) ↦ (Grp.X J).left) hK).trans
            (TauCeti.hopfSpec_obj_X_left R (TauCeti.DiagonalizableGroup.coordinateRing R (TauCeti.SplitTorus.characterGroup (Fin 1))).obj)) ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))))
      (fun _ ↦ rfl) hdef.symm
    exact htrans hdef
  have hcompatB' : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens))) ≫
        𝟙 (S[R]) =
      W.property.isoSpec.inv ≫ (W.toOpens.ι ≫ p) := by
    simp only [CategoryTheory.Category.comp_id]
    have hext : ∀ {Y : Scheme} {B : CommRingCat} (f g : Y ⟶ AlgebraicGeometry.Spec B),
        f.appTop = g.appTop → f = g := by
      intro Y B f g hfg
      have hf : f.appTop = (Scheme.ΓSpecIso B).hom ≫
          ((ΓSpec.adjunction.homEquiv Y (Opposite.op B)).symm f).unop := by
        have h2 : ((ΓSpec.adjunction.homEquiv Y (Opposite.op B))
            ((ΓSpec.adjunction.homEquiv Y (Opposite.op B)).symm f)).appTop = f.appTop :=
          congrArg Scheme.Hom.appTop (Equiv.apply_symm_apply _ f)
        rw [← h2]
        exact ΓSpec_adjunction_homEquiv_eq _
      have hg : g.appTop = (Scheme.ΓSpecIso B).hom ≫
          ((ΓSpec.adjunction.homEquiv Y (Opposite.op B)).symm g).unop := by
        have h2 : ((ΓSpec.adjunction.homEquiv Y (Opposite.op B))
            ((ΓSpec.adjunction.homEquiv Y (Opposite.op B)).symm g)).appTop = g.appTop :=
          congrArg Scheme.Hom.appTop (Equiv.apply_symm_apply _ g)
        rw [← h2]
        exact ΓSpec_adjunction_homEquiv_eq _
      apply (ΓSpec.adjunction.homEquiv Y (Opposite.op B)).symm.injective
      have hunop : ((ΓSpec.adjunction.homEquiv Y (Opposite.op B)).symm f).unop =
          ((ΓSpec.adjunction.homEquiv Y (Opposite.op B)).symm g).unop := by
        apply (cancel_epi (Scheme.ΓSpecIso B).hom).mp
        rw [← hf, ← hg, hfg]
      exact congrArg Opposite.op hunop
    apply hext
    refine (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).hom).mp ?_
    have hL : (AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens)))).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).hom =
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
          CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens)) := by
      have h := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens)))
      have h2 := congrArg (· ≫ (Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).hom) h
      simp only [CategoryTheory.Category.assoc, CategoryTheory.Iso.inv_hom_id,
        CategoryTheory.Category.comp_id] at h2
      conv_rhs => rw [h2]
      simp [CategoryTheory.Category.assoc]
    rw [hL, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, W.property.isoSpec_inv_appTop]
    show (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
          CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens)) =
        p.appTop ≫ W.toOpens.ι.appTop ≫ W.toOpens.topIso.hom ≫
          (Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).inv ≫
          (Scheme.ΓSpecIso (CommRingCat.of Γ(X, W.toOpens))).hom
    simp only [CategoryTheory.Category.assoc, CategoryTheory.Iso.inv_hom_id,
      CategoryTheory.Category.comp_id]
    have hι : W.toOpens.ι.appTop ≫ W.toOpens.topIso.hom =
        X.presheaf.map (homOfLE le_top).op := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
      exact (Functor.map_comp _ _ _).symm.trans
        (congrArg X.presheaf.map (Subsingleton.elim _ _))
    rw [hι]
    have hφ' : CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens)) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ p.appTop ≫
          X.presheaf.map (homOfLE le_top).op := by
      have halg : algebraMap R Γ(X, W.toOpens) =
          (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
            (op W.toOpens))).hom := rfl
      rw [halg]
      ext r
      simp [Scheme.baseRingToStructurePresheaf_app,
        AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply]
      rfl
    rw [hφ']
    simp [CategoryTheory.Category.assoc]
  have hcompatB : (W.toOpens.ι ≫ p) ≫ 𝟙 (S[R]) =
      W.property.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens))) := by
    simp only [CategoryTheory.Category.comp_id] at hcompatB' ⊢
    exact W.property.isoSpec.inv_comp_eq.mp hcompatB'.symm
  have hcompatH' : Spec.map (CommRingCat.ofHom (algebraMap R
        (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))) ≫ 𝟙 (S[R]) =
      (eqToIso hG).inv ≫ (G[R]).hom := by
    simp only [CategoryTheory.Category.comp_id] at hcompatH ⊢
    exact ((eqToIso hG).inv_comp_eq.mpr hcompatH).symm
  set e2 : pullback (G[R]).hom (W.toOpens.ι ≫ p) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R
        (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))))
        (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens)))) :=
    { hom := pullback.map (G[R]).hom (W.toOpens.ι ≫ p)
        (Spec.map (CommRingCat.ofHom (algebraMap R
          (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))))
        (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens))))
        (eqToIso hG).hom W.property.isoSpec.hom (𝟙 (S[R])) hcompatH hcompatB
      inv := pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R
          (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))))
        (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W.toOpens))))
        (G[R]).hom (W.toOpens.ι ≫ p) (eqToIso hG).inv W.property.isoSpec.inv (𝟙 (S[R]))
        hcompatH' hcompatB'
      hom_inv_id := by
        apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext <;> simp } with he2def
  have hpaste : IsPullback ((q ⁻¹ᵁ W.toOpens).ι ≫ π) (q ∣_ W.toOpens) (G[R]).hom
      (W.toOpens.ι ≫ p) :=
    (isPullback_morphismRestrict q W.toOpens).flip.paste_horiz
      (CategoryTheory.IsPullback.of_hasPullback (G[R]).hom p)
  set e3 : pullback (G[R]).hom (W.toOpens.ι ≫ p) ≅ (q ⁻¹ᵁ W.toOpens).toScheme :=
    hpaste.isoPullback.symm with he3def
  set commIso : (CommRingCat.of (Γ(X, W.toOpens) ⊗[R]
        MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) ≅
      CommRingCat.of (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) ⊗[R]
        Γ(X, W.toOpens)) :=
    (Algebra.TensorProduct.comm R Γ(X, W.toOpens)
      (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))).toRingEquiv.toCommRingCatIso
    with hcommIsoDef
  refine ⟨((Scheme.Spec).mapIso commIso.op).symm ≪≫ (pullbackSpecIso R
      (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) Γ(X, W.toOpens)).symm ≪≫
    e2.symm ≪≫ e3, ?_, ?_⟩
  · have hcomm : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫
        commIso.hom =
        CommRingCat.ofHom (↑(Algebra.TensorProduct.includeRight (R := R)
          (A := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))
          (B := Γ(X, W.toOpens))) :
          Γ(X, W.toOpens) →+*
            MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) ⊗[R]
              Γ(X, W.toOpens)) := by
      ext x
      simp [hcommIsoDef, Algebra.TensorProduct.comm_symm_tmul,
        Algebra.TensorProduct.includeLeftRingHom]
    refine (cancel_mono W.toOpens.ι).mp ?_
    simp [he2def, he3def, ← Spec.map_comp, hcomm, ← pullbackSpecIso_inv_snd,
      hpaste.isoPullback_hom_snd, morphismRestrict_ι]
  · have hcomm : CommRingCat.ofHom
        (↑(Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, W.toOpens))
          (B := MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :
          MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) →+*
            Γ(X, W.toOpens) ⊗[R]
              MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) ≫
        commIso.hom =
        CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
      ext y : 1
      simp only [hcommIsoDef, RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_comp,
        CommRingCat.ofHom_hom, RingHom.comp_apply, ConcreteCategory.comp_apply,
        Algebra.TensorProduct.includeLeftRingHom]
      congr 1
    simp [he2def, he3def, ← Spec.map_comp, hcomm, ← pullbackSpecIso_inv_fst,
      hpaste.isoPullback_hom_fst]
end HodgeAtoms
