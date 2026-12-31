module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.embedding_chart_id
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_realize
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
/-- Over a specified chart of the centre, a stack cone point gives a scheme
cone point representing its bundle section, and conversely every section
represented on the chart belongs to the stack image. -/
theorem coneSpecialization_zeroMark {K : Type} [Field K] {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {hW : IsSeparatedDMFiniteType W} {d : ℕ}
    {N P : StackFiniteLocallyFreeModule W.X} (ν : StackConormalSurjection w.left N)
    (G : NormalConeEmbeddingInBundle w hW d P)
    (G' : NormalConeEmbeddingInBundle w hW d (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N))
    (hp : P = stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N)
    (he : HEq G G')
    (hG : G'.IsInducedBy (𝟙 Z.X.toSchPseudofunctor)
      (λ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≪≫
       (ρ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left)).symm) ν) :
    ∀ (B : ClosedBaseChangeChart w.left) (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
      (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
      (e : (P.pullback B.u).dual.obj = (N.pullback B.u).dual.obj)
      (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
      (_ : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
      (T : Scheme.{0}) (v : G.bundle.total.toSchPseudofunctor.obj ⟨op T⟩),
    let C := (G.deformation.zero.toStackOver G.deformation.total).X
    let m := normalConeToTotalSpace B.immersion (P.pullback B.u) (eqToHom e ≫ ν.map B hB)
    let R := ∃ (f : (map G.bundle.proj).obj ⟨T,v⟩ ⟶ B.u)
      (c : Over.mk f.base ⟶ Over.mk B.immersion.normalConeToBase),
      G.bundle.universal.1 (op ⟨T,v⟩) = bundleChartSection P f (c ≫ m)
    (∀ (b : C.toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty ((G.embed.left.app ⟨op T⟩).toFunctor.obj b ≅ v) →
      ((map G.deformation.zeroProjection.left).obj ⟨T,b⟩ ⟶ B.u) → R) ∧
    (R → ∃ b : C.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty ((G.embed.left.app ⟨op T⟩).toFunctor.obj b ≅ v)) := by
  intro B et hB e j hj T v C m R
  obtain ⟨χ,_,charts⟩ := exists_embedding_chart_id ν G G' hp he hG
  obtain ⟨_,_,_,_,_,cB,_,_,_,_,_,_,n,_,hb,φ,term,hφ,val⟩ := charts B et hB e j hj
  let z := schemePointObject cB
  let p := (coGrothendieckMapIso χ).hom.app z
  let h : (map G.bundle.proj).obj ((map G.embed.left).obj z) ⟶ B.u := p ≫ n
  have hbase : h.base = B.immersion.normalConeToBase := by
    change p.base ≫ n.base = _
    have hp' : p.base = 𝟙 z.base :=
      (congrArg (fun a => a.base) (coGrothendieckMapIso_hom_app χ z)).trans
        (Pseudofunctor.CoGrothendieck.ι_map_base _ _ _)
    erw [hp',Category.id_comp]
    exact hb
  let ψ := (Over.homMk p.base rfl : Over.mk h.base ⟶ Over.mk n.base) ≫ φ
  have hψ : ψ.left = m.left := by
    change p.base ≫ φ.left = _
    unfold p
    rw [coGrothendieckMapIso_hom_app,Pseudofunctor.CoGrothendieck.ι_map_base]
    exact (Category.id_comp _).trans hφ
  have hz : G.bundle.universal.1 (op ((map G.embed.left).obj z)) = bundleChartSection P h ψ :=
    val.trans (map_bundleChartSection P p n φ)
  constructor
  · rintro b ⟨i⟩ l
    obtain ⟨k,_,_⟩ := (terminal_arrow_iff n).mp term ⟨T,b⟩ l
    let a : (⟨T,v⟩ : G.bundle.total.toSchPseudofunctor.CoGrothendieck) ⟶
        (map G.embed.left).obj z :=
      (Pseudofunctor.CoGrothendieck.ι G.bundle.total.toSchPseudofunctor T).map i.inv ≫
        (map G.embed.left).map k
    let r := (map G.bundle.proj).map a
    let c : Over.mk (r ≫ h).base ⟶ Over.mk B.immersion.normalConeToBase :=
      Over.homMk r.base (by exact congrArg (r.base ≫ ·) hbase.symm)
    refine ⟨r ≫ h,c,(G.bundle.universal.2 a.op).symm.trans ?_⟩
    change (P.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map r.op
      (G.bundle.universal.1 (op ((map G.embed.left).obj z))) = _
    rw [hz,map_bundleChartSection]
    exact congrArg (bundleChartSection P _) (Over.OverMorphism.ext (congrArg (r.base ≫ ·) hψ))
  · rintro ⟨f,c,ht⟩
    let d : Over.mk f.base ⟶ Over.mk h.base :=
      Over.homMk c.left ((congrArg (c.left ≫ ·) hbase).trans (Over.w c))
    exact coneSpecialization_zeroRealize G.bundle G.embed.left z h ψ hz v f d
      (ht.trans (congrArg (bundleChartSection P _) (Over.OverMorphism.ext
        (congrArg (c.left ≫ ·) hψ.symm))))
end HodgeAtoms.Stack
