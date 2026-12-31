module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_left_stages
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_right_stages.api
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "vars(" A ")" =>
  (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
local notation "pair(" R ")" =>
  (Arrow.leftFunc ⋙ Under.forget R ⋙ forget CommRingCat).prod'
    (Arrow.rightFunc ⋙ Under.forget R ⋙ forget CommRingCat)
local notation "atPair(" i ")" =>
  (((evaluation _ (Type _)).obj i).prod ((evaluation _ (Type _)).obj i))
open TauCeti.PolynomialResolution
local notation "alg(" u "," i ")" =>
  (@CommAlgCat.of _ _ _ _ ((u).app i).hom.toAlgebra)

/-- The relative polynomial comparisons on the two sites intertwine
the lifted map on the right with ordinary polynomial substitution. -/
theorem bigJFixed_tower_right_coordinates {C D : Type w} [SmallCategory C] [SmallCategory D]
    {A P R : Cᵒᵖ ⥤ CommRingCat.{w}} {B Q S : Dᵒᵖ ⥤ CommRingCat.{w}}
    {L : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w) ⥤ Arrow (Under A)}
    {M : (Dᵒᵖ ⥤ Type w) × (Dᵒᵖ ⥤ Type w) ⥤ Arrow (Under B)}
    (a : L ⊣ vars(A)) (b : M ⊣ vars(B)) (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S) :
    let G := a.toComonad
    let H := b.toComonad
    let X := towerTarget u v
    let Y := towerTarget u' v'
    let Z := presheafCotangentAugmentedStages v
    let Z' := presheafCotangentAugmentedStages v'
    let T := G.simplicialResolution.obj X
    let T' := H.simplicialResolution.obj Y
    ∃ (ψ : ∀ n, (T.obj n).right.right ⟶ (Z.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (T.map θ).right.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right) ∧
      (∀ n, ψ n ≫ (Z.obj n).hom.right = ((G.simplicialResolutionAugmentation X).app n).right.right) ∧
      (∀ n, (T.obj n).hom.right ≫ ψ n =
        ((G.simplicialResolutionAugmentation X).app n).left.right ≫ (Z.obj n).left.hom) ∧
    ∃ (ψ' : ∀ n, (T'.obj n).right.right ⟶ (Z'.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (T'.map θ).right.right ≫ ψ' m = ψ' n ≫ (Z'.map θ).left.right) ∧
      (∀ n, ψ' n ≫ (Z'.obj n).hom.right = ((H.simplicialResolutionAugmentation Y).app n).right.right) ∧
      (∀ n, (T'.obj n).hom.right ≫ ψ' n =
        ((H.simplicialResolutionAugmentation Y).app n).left.right ≫ (Z'.obj n).left.hom) ∧
    ∀ (i : Cᵒᵖ) (j : Dᵒᵖ) (α : A.obj i ⟶ B.obj j) (β : P.obj i ⟶ Q.obj j)
      (γ : R.obj i ⟶ S.obj j) (_h : u.app i ≫ β = α ≫ u'.app j)
      (_k : v.app i ≫ γ = β ≫ v'.app j),
      let U := (Under.post (X := A) ((evaluation _ _).obj i)).mapArrow
      let F := (Under.post (X := B) ((evaluation _ _).obj j) ⋙ Under.map α).mapArrow
      let W := pair(A.obj i)
      ∀ p : ∀ n, U.obj ((G.resolutionStage n).obj X) ⟶ F.obj ((H.resolutionStage n).obj Y),
        (p 0).left.right = β → (p 0).right.right = γ →
        (∀ n, atPair(i).map (a.unit.app (vars(A).obj ((G.resolutionStage n).obj X))) ≫
          W.map (p (n+1)) = W.map (p n) ≫
          atPair(j).map (b.unit.app (vars(B).obj ((H.resolutionStage n).obj Y)))) →

        ∀ n (x : (T.obj (op (SimplexCategory.mk n))).right.right.obj i),
          (ψ' (op (SimplexCategory.mk n))).app j ((p (n+1)).right.right x) =
            (stageEquiv v' j (n+1)).symm
              (TauCeti.PolynomialResolution.map β.hom γ.hom (n+1)
                (stageEquiv v i (n+1) ((ψ (op (SimplexCategory.mk n))).app i x))) := by
  intro G H X Y Z Z' T T'
  obtain ⟨ψ,hn,he,hc,l,l0,ll,lr,el⟩ := bigJFixed_tower_right_stages u v a
  obtain ⟨ψ',hn',he',hc',r,r0,rl,rr,er⟩ := bigJFixed_tower_right_stages u' v' b
  refine ⟨ψ,hn,he,hc,ψ',hn',he',hc',?_⟩
  intro i j α β γ h k U F W p p0 p1 ps
  let J := Adjunction.adjunctionOfEquivLeft (homEquiv P) (homEquiv_natural P)
  let J' := Adjunction.adjunctionOfEquivLeft (homEquiv Q) (homEquiv_natural Q)
  let N := fun n => (J.toComonad.resolutionStage n).obj (Under.mk v)
  let N' := fun n => (J'.toComonad.resolutionStage n).obj (Under.mk v')
  let m := TauCeti.PolynomialResolution.map (B := alg(v,i)) (C := alg(v',j)) β.hom γ.hom
  let t : ∀ n, (N n).right.obj i ⟶ (N' n).right.obj j
    | 0 => γ
    | n+1 => CommRingCat.ofHom
      ((stageEquiv v' j (n+1)).symm.toRingHom.comp ((m (n+1)).comp (stageEquiv v i (n+1)).toRingHom))
  have ht (n) : (N n).hom.app i ≫ t n = β ≫ (N' n).hom.app j := by
    cases n with
    | zero => exact k
    | succ n =>
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      change (stageEquiv v' j (n+1)).symm
        (m (n+1) (stageEquiv v i (n+1) (MvPolynomial.C c))) = MvPolynomial.C (β.hom c)
      rw [presheafPolynomialStageMapAuxC' v i.unop]
      unfold m
      rw [map_stage_succ]
      change (stageEquiv v' j (n+1)).symm
        (MvPolynomial.map β.hom (MvPolynomial.rename (m n) (MvPolynomial.C c))) = _
      rw [MvPolynomial.rename_C, MvPolynomial.map_C, presheafPolynomialStageMapAuxCsymm v' j.unop]
  let z (n) : U.obj (towerTarget u (N n).hom) ⟶ F.obj (towerTarget u' (N' n).hom) :=
    Arrow.homMk (Under.homMk β h) (Under.homMk (t n) (by
      change (u.app i ≫ (N n).hom.app i) ≫ t n = α ≫ u'.app j ≫ (N' n).hom.app j
      rw [Category.assoc, ht, ← Category.assoc, h, Category.assoc])) (by
        apply Under.UnderMorphism.ext
        exact (ht n).symm)
  have tx (n) (x : (N n).right.obj i) :
      t (n+1) ((J.unit.app ((forgetFunctor P).obj (N n))).app i x) =
      (J'.unit.app ((forgetFunctor Q).obj (N' n))).app j (t n x) := by
    cases n
    all_goals
      first | rename_i d; let n := d+1 | let n := 0
      change (stageEquiv v' j (n+1)).symm
        (m (n+1) (stageEquiv v i (n+1) (MvPolynomial.X x))) = MvPolynomial.X (t n x)
      apply (stageEquiv v' j (n+1)).injective
      rw [RingEquiv.apply_symm_apply]
      change m (n+1) ((MvPolynomial.renameEquiv (P.obj i) (stageEquiv v i n).toEquiv).toRingEquiv _) =
        (MvPolynomial.renameEquiv (Q.obj j) (stageEquiv v' j n).toEquiv).toRingEquiv _
      simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      have ee : (stageEquiv v' j n).toEquiv (t n x) = m n (stageEquiv v i n x) := by
        first
        | change (stageEquiv v' j n) ((stageEquiv v' j n).symm (m n (stageEquiv v i n x))) = _
          exact RingEquiv.apply_symm_apply _ _
        | unfold n m
          rw [map_stage_zero]
          rfl
      rw [ee]
      unfold m
      rw [map_stage_succ]
      change MvPolynomial.map β.hom (MvPolynomial.rename (m n) (MvPolynomial.X _)) = _
      rw [MvPolynomial.rename_X, MvPolynomial.map_X]
      rfl
  have sq (n) : p n ≫ F.map (r n) = U.map (l n) ≫ z n := by
    induction n with
    | zero =>
      rw [l0, r0]
      change p 0 ≫ F.map (𝟙 Y) = U.map (𝟙 X) ≫ z 0
      erw [F.map_id Y, U.map_id X, Category.comp_id, Category.id_comp]
      apply Arrow.hom_ext
      · apply Under.UnderMorphism.ext
        exact p0
      · apply Under.UnderMorphism.ext
        exact p1
    | succ n ih =>
      apply bigJFixed_unit_sections A a (vars(A).obj ((G.resolutionStage n).obj X)) i
      apply Prod.ext
      · apply ConcreteCategory.hom_ext
        intro x
        have e := congrArg (fun f => f.1 x) (ps n)
        have d := congrArg (fun f => f.app j ((p n).left.right x)) (rl n)
        have c := congrArg (fun f => f.app i x) (ll n)
        have w := congrArg (fun f => f.left.right x) ih
        exact (congrArg (fun y => (r (n+1)).left.right.app j y) e).trans
          (d.trans (w.trans (congrArg (fun y => β y) c.symm)))
      · apply ConcreteCategory.hom_ext
        intro x
        have e := congrArg (fun f => f.2 x) (ps n)
        have d := congrArg (fun f => f.app j ((p n).right.right x)) (rr n)
        have c := congrArg (fun f => f.app i x) (lr n)
        have w := congrArg (fun f => f.right.right x) ih
        exact (congrArg (fun y => (r (n+1)).right.right.app j y) e).trans
          (d.trans ((congrArg (fun y =>
            (J'.unit.app ((forgetFunctor Q).obj (N' n))).app j y) w).trans
            ((tx n _).symm.trans (congrArg (fun y => t (n+1) y) c.symm))))
  intro n x
  rw [el, er]
  exact congrArg (fun f => f.right.right x) (sq (n+1))

end HodgeAtoms.Stack
