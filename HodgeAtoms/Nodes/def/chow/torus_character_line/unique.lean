module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules.sections_is_sheaf.finite_locally_free_morphism_descent
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FpqcEffectiveUnconditional

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry (QuasicoherentSheaf FiniteLocallyFreeSheaf)
open TauCeti.AlgebraicGeometry.Descent (qcohPseudofunctor)

namespace HodgeAtoms.Stack

universe u

private theorem modulePullbackMapCompIso_app {X P Y : Scheme.{u}} (π : P ⟶ X) (f : Y ⟶ P)
    {q : Y ⟶ X} (hf : f ≫ π = q) (M : X.Modules) :
    (Cat.Hom.toNatIso (Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.mapComp'
      π.op.toLoc f.op.toLoc q.op.toLoc (by rw [← hf]; rfl))).app M =
    (Scheme.Modules.pullbackCongr hf).symm.app M ≪≫
      (Scheme.Modules.pullbackComp f π).symm.app M := by
  subst hf
  apply Iso.ext
  change ((Scheme.Modules.pullbackComp f π).symm.app M).hom =
    ((Scheme.Modules.pullbackCongr rfl).symm.app M ≪≫
      (Scheme.Modules.pullbackComp f π).symm.app M).hom
  simp [Scheme.Modules.pullbackCongr]

private theorem qcohMapCompHom_app {X P Y : Scheme.{u}} (π : P ⟶ X) (f : Y ⟶ P)
    {q : Y ⟶ X} (hf : f ≫ π = q) {M : X.Modules} (hM : Scheme.Modules.isFiniteLocallyFree X M) :
    (((qcohPseudofunctor.mapComp' π.op.toLoc f.op.toLoc q.op.toLoc (by rw [← hf]; rfl))).hom.toNatTrans.app
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨M, hM⟩)).hom =
    (Scheme.Modules.pullbackCongr hf).inv.app M ≫
      (Scheme.Modules.pullbackComp f π).inv.app M := by
  have h := congrArg Iso.hom (modulePullbackMapCompIso_app π f hf M)
  simp only [Cat.Hom.toNatIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_hom] at h
  simp [qcohPseudofunctor]
  exact h

private theorem qcohMapCompInv_app {X P Y : Scheme.{u}} (π : P ⟶ X) (f : Y ⟶ P)
    {q : Y ⟶ X} (hf : f ≫ π = q) {M : X.Modules} (hM : Scheme.Modules.isFiniteLocallyFree X M) :
    (((qcohPseudofunctor.mapComp' π.op.toLoc f.op.toLoc q.op.toLoc (by rw [← hf]; rfl))).inv.toNatTrans.app
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨M, hM⟩)).hom =
    (Scheme.Modules.pullbackComp f π).hom.app M ≫
      (Scheme.Modules.pullbackCongr hf).hom.app M := by
  have h := congrArg Iso.inv (modulePullbackMapCompIso_app π f hf M)
  simp only [Cat.Hom.toNatIso_inv, Iso.trans_inv, Iso.symm_inv, Iso.app_inv] at h
  simp [qcohPseudofunctor]
  exact h

private theorem presheafHom_map_hom {X : Scheme.{u}} {M N : X.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree X M) (hN : Scheme.Modules.isFiniteLocallyFree X N)
    {W Z : Over X} (p : Z ⟶ W)
    (θ : (qcohPseudofunctor.presheafHom
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨M, hM⟩)
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨N, hN⟩)).obj (op W)) :
    (((qcohPseudofunctor.presheafHom
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨M, hM⟩)
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨N, hN⟩)).map p.op
      θ)).hom =
    (Scheme.Modules.pullbackCongr p.w.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp p.left W.hom).inv.app M ≫
      (Scheme.Modules.pullback p.left).map θ.hom ≫
      (Scheme.Modules.pullbackComp p.left W.hom).hom.app N ≫
      (Scheme.Modules.pullbackCongr p.w.symm).inv.app N := by
  show (@CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom _ _ qcohPseudofunctor
    X X ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨M, hM⟩)
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨N, hN⟩)
    W.left W.hom W.hom θ Z.left p.left Z.hom Z.hom p.w p.w).hom = _
  simp only [CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  show (((qcohPseudofunctor.mapComp' W.hom.op.toLoc p.left.op.toLoc Z.hom.op.toLoc (by
      rw [← p.w]; rfl))).hom.toNatTrans.app
        ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨M, hM⟩)).hom ≫
      ((qcohPseudofunctor.map p.left.op.toLoc).toFunctor.map θ).hom ≫
      (((qcohPseudofunctor.mapComp' W.hom.op.toLoc p.left.op.toLoc Z.hom.op.toLoc (by
      rw [← p.w]; rfl))).inv.toNatTrans.app
        ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨N, hN⟩)).hom = _
  rw [qcohMapCompHom_app W.hom p.left p.w hM, qcohMapCompInv_app W.hom p.left p.w hN]
  rfl

/-- Pulling back along `π` a morphism between the pullbacks along the identity, conjugated by the
comparison isomorphisms, is the pullback of the morphism read on `X`. -/
private theorem pullback_conj_id {X P : Scheme.{u}} (π : P ⟶ X) {M N : X.Modules}
    (t : (Scheme.Modules.pullback (𝟙 X)).obj M ⟶ (Scheme.Modules.pullback (𝟙 X)).obj N) :
    (Scheme.Modules.pullbackCongr (Category.comp_id π).symm).hom.app M ≫
      (Scheme.Modules.pullbackComp π (𝟙 X)).inv.app M ≫
      (Scheme.Modules.pullback π).map t ≫
      (Scheme.Modules.pullbackComp π (𝟙 X)).hom.app N ≫
      (Scheme.Modules.pullbackCongr (Category.comp_id π).symm).inv.app N =
    (Scheme.Modules.pullback π).map ((Scheme.Modules.pullbackId X).inv.app M ≫ t ≫
      (Scheme.Modules.pullbackId X).hom.app N) := by
  have hcs : ∀ {A B : Scheme.{u}} {a b : A ⟶ B} (h : a = b) (M : B.Modules),
      (Scheme.Modules.pullbackCongr h.symm).hom.app M =
        (Scheme.Modules.pullbackCongr h).inv.app M ∧
      (Scheme.Modules.pullbackCongr h.symm).inv.app M =
        (Scheme.Modules.pullbackCongr h).hom.app M := by
    intro A B a b h M
    subst h
    exact ⟨rfl, rfl⟩
  have hinv : (Scheme.Modules.pullbackCongr (Category.comp_id π)).inv.app M ≫
        (Scheme.Modules.pullbackComp π (𝟙 X)).inv.app M =
      (Scheme.Modules.pullback π).map ((Scheme.Modules.pullbackId X).inv.app M) :=
    congrArg Iso.inv
      (Iso.ext (Scheme.Modules.pullbackComp_id_hom π M) :
        (Scheme.Modules.pullbackComp π (𝟙 X)).app M ≪≫
          (Scheme.Modules.pullbackCongr (Category.comp_id π)).app M =
        (Scheme.Modules.pullback π).mapIso ((Scheme.Modules.pullbackId X).app M))
  rw [(hcs (Category.comp_id π) M).1, (hcs (Category.comp_id π) N).2, Functor.map_comp,
    Functor.map_comp, ← hinv]
  refine (Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact Scheme.Modules.pullbackComp_id_hom π N

/-- The conjugate of the pullback of a morphism read on the pullbacks along the identity is its
pullback along `π`. -/
private theorem pullback_conj_id' {X P : Scheme.{u}} (π : P ⟶ X) {M N : X.Modules} (ψ : M ⟶ N) :
    (Scheme.Modules.pullbackCongr (Category.comp_id π).symm).hom.app M ≫
      (Scheme.Modules.pullbackComp π (𝟙 X)).inv.app M ≫
      (Scheme.Modules.pullback π).map ((Scheme.Modules.pullbackId X).hom.app M ≫ ψ ≫
        (Scheme.Modules.pullbackId X).inv.app N) ≫
      (Scheme.Modules.pullbackComp π (𝟙 X)).hom.app N ≫
      (Scheme.Modules.pullbackCongr (Category.comp_id π).symm).inv.app N =
    (Scheme.Modules.pullback π).map ψ :=
  (pullback_conj_id π _).trans (congrArg (Scheme.Modules.pullback π).map (by simp))

/-- Descent of morphisms between finite locally free modules along a flat
surjective affine morphism: a morphism over the cover whose two pullbacks to
any test scheme agree descends uniquely. -/
theorem flfHom_descent_existsUnique {X P : Scheme.{u}} (π : P ⟶ X)
    [IsAffineHom π] [Flat π] [Surjective π]
    {M N : X.Modules} (hM : Scheme.Modules.isFiniteLocallyFree X M)
    (hN : Scheme.Modules.isFiniteLocallyFree X N)
    (φ : (Scheme.Modules.pullback π).obj M ⟶ (Scheme.Modules.pullback π).obj N)
    (hcompat : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P) (h : f₁ ≫ π = f₂ ≫ π),
      ((Scheme.Modules.pullbackComp f₁ π).inv.app M ≫
          (Scheme.Modules.pullback f₁).map φ ≫
          (Scheme.Modules.pullbackComp f₁ π).hom.app N) =
        (Scheme.Modules.pullbackCongr h).hom.app M ≫
          (Scheme.Modules.pullbackComp f₂ π).inv.app M ≫
          (Scheme.Modules.pullback f₂).map φ ≫
          (Scheme.Modules.pullbackComp f₂ π).hom.app N ≫
          (Scheme.Modules.pullbackCongr h).inv.app N) :
    ∃! ψ : M ⟶ N, (Scheme.Modules.pullback π).map ψ = φ := by
  classical
  let M' := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨M, hM⟩
  let N' := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨N, hN⟩
  let φ' : (qcohPseudofunctor.presheafHom M' N').obj (op (Over.mk π)) :=
    ObjectProperty.homMk φ
  have hSheafq := Pseudofunctor.IsPrestack.isSheaf (F := qcohPseudofunctor)
    (J := Scheme.fpqcTopology) M' N'
  let f₀ : Over.mk π ⟶ Over.mk (𝟙 X) := Over.homMk π (Category.comp_id π)
  have hmem : Sieve.generate (Presieve.singleton f₀) ∈
      (Scheme.fpqcTopology.over X) (Over.mk (𝟙 X)) := by
    rw [← Presieve.ofArrows_pUnit.{0}, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_ofArrows]
    refine Precoverage.generate_mem_toGrothendieck ?_
    rw [Presieve.ofArrows_pUnit]
    exact π.singleton_mem_fpqcPrecoverage
  have hFor := ((isSheaf_iff_isSheaf_of_type _ _).1 hSheafq).isSheafFor _ hmem
  have hinj : ∀ {Y : Scheme.{u}} {g : Y ⟶ X}
      {a b : ((qcohPseudofunctor.map g.op.toLoc).toFunctor.obj M' ⟶
        (qcohPseudofunctor.map g.op.toLoc).toFunctor.obj N')}, a.hom = b.hom → a = b := by
    intro Y g a b h
    obtain ⟨ha⟩ := a
    obtain ⟨hb⟩ := b
    congr
  have hcompat' : ∀ {Z : Over X} (p₁ p₂ : Z ⟶ Over.mk π), p₁ ≫ f₀ = p₂ ≫ f₀ →
      (qcohPseudofunctor.presheafHom M' N').map p₁.op φ' =
        (qcohPseudofunctor.presheafHom M' N').map p₂.op φ' := by
    intro Z p₁ p₂ _h
    apply hinj
    rw [presheafHom_map_hom hM hN p₁ φ', presheafHom_map_hom hM hN p₂ φ']
    have hc := hcompat p₁.left p₂.left (p₁.w.trans p₂.w.symm)
    have hcong : (Scheme.Modules.pullbackCongr p₁.w.symm) =
        (Scheme.Modules.pullbackCongr p₂.w.symm) ≪≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm) := by
      apply Iso.ext
      simp [Scheme.Modules.pullbackCongr]
    calc (Scheme.Modules.pullbackCongr p₁.w.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp p₁.left π).inv.app M ≫
          (Scheme.Modules.pullback p₁.left).map φ ≫
          (Scheme.Modules.pullbackComp p₁.left π).hom.app N ≫
          (Scheme.Modules.pullbackCongr p₁.w.symm).inv.app N
        = (Scheme.Modules.pullbackCongr p₂.w.symm).hom.app M ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).hom.app M ≫
          (Scheme.Modules.pullbackComp p₁.left π).inv.app M ≫
          (Scheme.Modules.pullback p₁.left).map φ ≫
          (Scheme.Modules.pullbackComp p₁.left π).hom.app N ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).inv.app N ≫
          (Scheme.Modules.pullbackCongr p₂.w.symm).inv.app N := by
          simp only [hcong, Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
            NatTrans.comp_app, Category.assoc]
      _ = (Scheme.Modules.pullbackCongr p₂.w.symm).hom.app M ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).hom.app M ≫
          ((Scheme.Modules.pullbackComp p₁.left π).inv.app M ≫
            (Scheme.Modules.pullback p₁.left).map φ ≫
            (Scheme.Modules.pullbackComp p₁.left π).hom.app N) ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).inv.app N ≫
          (Scheme.Modules.pullbackCongr p₂.w.symm).inv.app N := by
          simp only [Category.assoc]
      _ = (Scheme.Modules.pullbackCongr p₂.w.symm).hom.app M ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).hom.app M ≫
          ((Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm)).hom.app M ≫
            ((Scheme.Modules.pullbackComp p₂.left π).inv.app M ≫
              (Scheme.Modules.pullback p₂.left).map φ ≫
              (Scheme.Modules.pullbackComp p₂.left π).hom.app N) ≫
            (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm)).inv.app N) ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).inv.app N ≫
          (Scheme.Modules.pullbackCongr p₂.w.symm).inv.app N :=
          congrArg (fun t => (Scheme.Modules.pullbackCongr p₂.w.symm).hom.app M ≫
            (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).hom.app M ≫ t ≫
            (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).inv.app N ≫
            (Scheme.Modules.pullbackCongr p₂.w.symm).inv.app N) hc
      _ = (Scheme.Modules.pullbackCongr p₂.w.symm).hom.app M ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).hom.app M ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm)).hom.app M ≫
          (Scheme.Modules.pullbackComp p₂.left π).inv.app M ≫
          (Scheme.Modules.pullback p₂.left).map φ ≫
          (Scheme.Modules.pullbackComp p₂.left π).hom.app N ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm)).inv.app N ≫
          (Scheme.Modules.pullbackCongr (p₁.w.trans p₂.w.symm).symm).inv.app N ≫
          (Scheme.Modules.pullbackCongr p₂.w.symm).inv.app N := by
          simp only [Category.assoc]
      _ = (Scheme.Modules.pullbackCongr p₂.w.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp p₂.left π).inv.app M ≫
          (Scheme.Modules.pullback p₂.left).map φ ≫
          (Scheme.Modules.pullbackComp p₂.left π).hom.app N ≫
          (Scheme.Modules.pullbackCongr p₂.w.symm).inv.app N := by
          simp [Scheme.Modules.pullbackCongr, Category.assoc]
  obtain ⟨y, hy, hyuniq⟩ := (Presieve.isSheafFor_singleton.1 hFor) φ' hcompat'
  let ψ : M ⟶ N := (Scheme.Modules.pullbackId X).inv.app M ≫ y.hom ≫
    (Scheme.Modules.pullbackId X).hom.app N
  have hψ : (Scheme.Modules.pullback π).map ψ = φ := by
    have hyhom := congrArg (fun t => t.hom) hy
    rw [presheafHom_map_hom hM hN f₀ y] at hyhom
    exact (pullback_conj_id π y.hom).symm.trans hyhom
  refine ⟨ψ, hψ, fun ψ' hψ' => ?_⟩
  have hy' : (qcohPseudofunctor.presheafHom M' N').map f₀.op
      (ObjectProperty.homMk ((Scheme.Modules.pullbackId X).hom.app M ≫ ψ' ≫
        (Scheme.Modules.pullbackId X).inv.app N)) = φ' := by
    apply hinj
    show ((qcohPseudofunctor.presheafHom
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨M, hM⟩)
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj ⟨N, hN⟩)).map f₀.op
      (ObjectProperty.homMk ((Scheme.Modules.pullbackId X).hom.app M ≫ ψ' ≫
        (Scheme.Modules.pullbackId X).inv.app N))).hom = φ
    refine Eq.trans (presheafHom_map_hom hM hN f₀ _) ?_
    exact (pullback_conj_id' π ψ').trans hψ'
  have hyy := hyuniq _ hy'
  have hψeq : (Scheme.Modules.pullbackId X).hom.app M ≫ ψ' ≫
      (Scheme.Modules.pullbackId X).inv.app N = y.hom :=
    congrArg (fun t => t.hom) hyy
  calc ψ' = (Scheme.Modules.pullbackId X).inv.app M ≫
        ((Scheme.Modules.pullbackId X).hom.app M ≫ ψ' ≫
          (Scheme.Modules.pullbackId X).inv.app N) ≫
        (Scheme.Modules.pullbackId X).hom.app N := by simp
    _ = ψ := by rw [hψeq]; rfl

end HodgeAtoms.Stack
