module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Descent.Affine
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- An invariant section of an algebraic space descends along an étale surjective morphism. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_descends_affine_etale.representable.affine_square_compatible.descend_section"]
theorem finite_scheme_descends_affine_etale_representable_affine_square_compatible_descend_section
    {E U V Z Z' : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj E) (ι : U ⟶ E) (p : V ⟶ U)
    (hp : Etale p) (hpsurj : Surjective p)
    (f : Z ⟶ V)
    (D : TauCeti.DescentDatum p (Over.mk f))
    (f' : Z' ⟶ U)
    (hf : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p (Over.mk f')) D)
    [IsIso hf.hom]
    (s : yoneda.obj Z ⟶ F)
    (hbase : s ≫ q = yoneda.map (f ≫ p ≫ ι))
    (hinv : yoneda.map D.act ≫ s =
      yoneda.map (pullback.snd p (f ≫ p)) ≫ s) :
    ∃ (φ : yoneda.obj Z' ⟶ pullback q (yoneda.map ι)),
      φ ≫ pullback.snd q (yoneda.map ι) = yoneda.map f' ∧
      yoneda.map (inv hf.hom.left ≫ pullback.fst f' p) ≫
        φ ≫ pullback.fst q (yoneda.map ι) = s := by
  classical
  -- Étale morphisms are flat and locally of finite presentation.
  haveI hpflat : Flat p := (Etale.iff_flat_and_formallyUnramified.mp hp).1
  haveI hplfp : LocallyOfFinitePresentation p :=
    (Etale.iff_flat_and_formallyUnramified.mp hp).2.2
  haveI hpEtale : Etale p := hp
  haveI hpSurj : Surjective p := hpsurj
  -- The cover of `Z'` obtained by base change of `p` along `f'`.
  have hdpc : pullback.snd f' p ≫ p = pullback.fst f' p ≫ f' :=
    (pullback.condition (f := f') (g := p)).symm
  have hw : hf.hom.left ≫ f = pullback.snd f' p := Over.w hf.hom
  haveI hcetale : Etale (pullback.fst f' p) := inferInstance
  haveI hcflat : Flat (pullback.fst f' p) :=
    (Etale.iff_flat_and_formallyUnramified.mp hcetale).1
  haveI hclfp : LocallyOfFinitePresentation (pullback.fst f' p) :=
    (Etale.iff_flat_and_formallyUnramified.mp hcetale).2.2
  haveI hcsurj : Surjective (pullback.fst f' p) := inferInstance
  -- The cover generates an fppf covering sieve, and `F` is a sheaf for it.
  have hcov : Sieve.generate (Presieve.singleton (pullback.fst f' p)) ∈
      Scheme.fppfTopology Z' :=
    Precoverage.generate_mem_toGrothendieck
      (pullback.fst f' p).singleton_mem_fppfPrecoverage
  have hsheaf : Presieve.IsSheafFor F (Presieve.singleton (pullback.fst f' p)) :=
    ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F).1 hF.isSheaf).isSheafFor
      (Presieve.singleton (pullback.fst f' p)) hcov
  -- The section over the cover, and its base.
  set α' : yoneda.obj (pullback f' p) ⟶ F := yoneda.map hf.hom.left ≫ s with hα'def
  have hα'q : α' ≫ q = yoneda.map (pullback.fst f' p ≫ f' ≫ ι) := by
    rw [hα'def, Category.assoc, hbase, ← Functor.map_comp, ← Category.assoc,
      hw, ← Category.assoc, ← pullback.condition (f := f') (g := p)]
    rfl
  -- Compatibility of the induced family along spans, via the descent datum.
  have hcomp' : ∀ {W : Scheme.{u}} (g₁ g₂ : W ⟶ pullback f' p),
      g₁ ≫ pullback.fst f' p = g₂ ≫ pullback.fst f' p →
      yoneda.map g₁ ≫ α' = yoneda.map g₂ ≫ α' := by
    intro W g₁ g₂ hcomm
    have hact : (g₁ ≫ pullback.snd f' p) ≫ p = (g₂ ≫ hf.hom.left) ≫ f ≫ p := by
      calc (g₁ ≫ pullback.snd f' p) ≫ p
          = g₁ ≫ (pullback.snd f' p ≫ p) := Category.assoc _ _ _
        _ = g₁ ≫ (pullback.fst f' p ≫ f') := by rw [hdpc]
        _ = (g₁ ≫ pullback.fst f' p) ≫ f' := (Category.assoc _ _ _).symm
        _ = (g₂ ≫ pullback.fst f' p) ≫ f' := by rw [hcomm]
        _ = g₂ ≫ (pullback.fst f' p ≫ f') := Category.assoc _ _ _
        _ = g₂ ≫ (pullback.snd f' p ≫ p) := by rw [← hdpc]
        _ = (g₂ ≫ hf.hom.left) ≫ (f ≫ p) := by rw [← hw]; simp [Category.assoc]
    have hl : pullback.lift (g₁ ≫ pullback.snd f' p) (g₂ ≫ hf.hom.left) hact ≫ D.act
        = g₁ ≫ hf.hom.left := by
      refine (TauCeti.DescentDatum.Hom.lift_comp_act hf
        (c := g₁ ≫ pullback.snd f' p) (y := g₂) hact).trans ?_
      congr 1
      apply pullback.hom_ext
      · rw [pullback.lift_fst]; exact hcomm.symm
      · exact pullback.lift_snd _ _ _
    rw [hα'def, ← Functor.map_comp_assoc, ← hl, Functor.map_comp, Category.assoc, hinv,
      ← Functor.map_comp_assoc, pullback.lift_snd, Functor.map_comp, Category.assoc]
  -- The elements of `F` over the cover agree along every span.
  have hb : ∀ {W : Scheme.{u}} (g : W ⟶ pullback f' p),
      F.map g.op (yonedaEquiv α') = yonedaEquiv (yoneda.map g ≫ α') := by
    intro W g
    exact yonedaEquiv_naturality α' g
  -- The sheaf property for the singleton cover, in element form.
  rw [Presieve.isSheafFor_singleton] at hsheaf
  -- The section over the cover is span-compatible, by the descent datum.
  have hspan : ∀ {W : Scheme.{u}} (p₁ p₂ : W ⟶ pullback f' p),
      p₁ ≫ pullback.fst f' p = p₂ ≫ pullback.fst f' p →
      F.map p₁.op (yonedaEquiv α') = F.map p₂.op (yonedaEquiv α') := by
    intro W p₁ p₂ hcomm
    rw [hb p₁, hb p₂, hcomp' p₁ p₂ hcomm]
  obtain ⟨y, hy, -⟩ := hsheaf (yonedaEquiv α') hspan
  -- The descended section restricts back to `α'` along the cover.
  have hαcov : yoneda.map (pullback.fst f' p) ≫ yonedaEquiv.symm y = α' := by
    rw [yonedaEquiv_symm_naturality_left (pullback.fst f' p) F y, hy, Equiv.symm_apply_apply]
  -- Base compatibility, by separation of the representable sheaf `yoneda.obj E`.
  have hEsheaf : Presieve.IsSheafFor (yoneda.obj E)
      (Presieve.singleton (pullback.fst f' p)) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (yoneda.obj E)).isSheafFor (Presieve.singleton (pullback.fst f' p)) hcov
  have hinj : Function.Injective ((yoneda.obj E).map (pullback.fst f' p).op) :=
    Presieve.isSeparatedFor_singleton.1 hEsheaf.isSeparatedFor
  have hαq : yonedaEquiv.symm y ≫ q = yoneda.map (f' ≫ ι) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
    apply hinj
    rw [← NatTrans.naturality_apply, hy, ← yonedaEquiv_comp, hα'q, yonedaEquiv_yoneda_map]
    rfl
  refine ⟨pullback.lift (yonedaEquiv.symm y) (yoneda.map f')
    (by rw [← Functor.map_comp]; exact hαq),
    pullback.lift_snd _ _ _, ?_⟩
  rw [pullback.lift_fst, Functor.map_comp, Category.assoc, hαcov, hα'def, ← Category.assoc,
    ← Functor.map_comp, IsIso.inv_hom_id]
  simp

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
