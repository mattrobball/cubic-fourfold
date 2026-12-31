module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loop.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop.api
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- Changing the chosen comparison with the projected family conjugates
the normalized domain loop. -/
theorem bigJFixed_normalized_cell {M B Z Q W : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) {x y : Q ⟶ M} (e : x ≅ y) (ep : j ≫ pr ≅ y) (ea : j ≫ act ≅ x)
    (w : W ⟶ Q) (l : x ≫ p ≅ x ≫ p)
    (h : bigJFixed_normalized_loop p pr act u j x (ep ≪≫ e.symm) ea w l) :
    ∃ r : y ≫ p ≅ y ≫ p, bigJFixed_normalized_loop p pr act u j y ep (ea ≪≫ e) w r ∧
      whiskerRightIso e p ≪≫ r = l ≪≫ whiskerRightIso e p := by
  obtain ⟨hw,hl⟩ := (bigJFixed_normalized_loop_iff ..).mp h
  let b := whiskerRightIso e p
  let c := (ρ_ (x ≫ p)).symm
  have hd := (hl (x ≫ p) (𝟙 B) c l).mpr (by
    apply Iso.ext
    ext V z
    change 𝟙 _ ≫ cellAt l.hom V z = cellAt l.hom V z ≫ 𝟙 _
    erw [Category.id_comp,Category.comp_id])
  have he : bigJFixed_domain_loop p pr act u j y ep (ea ≪≫ e) (x ≫ p) (𝟙 B) (b.symm ≪≫ c) l := by
    apply (bigJFixed_domain_loop_iff ..).mpr
    intro V z
    have ht := (bigJFixed_domain_loop_iff ..).mp hd V z
    change F(p,V).map (cellAt ep.hom V z ≫ cellAt e.inv V z) ≫ 𝟙 _ ≫ cellAt l.hom V z =
      cellAt u.hom V (F(j,V).obj z) ≫ F(p,V).map (cellAt ea.hom V z) ≫ 𝟙 _ at ht
    change F(p,V).map (cellAt ep.hom V z) ≫
        (F(p,V).map (cellAt e.inv V z) ≫ 𝟙 _) ≫ cellAt l.hom V z =
      cellAt u.hom V (F(j,V).obj z) ≫ F(p,V).map (cellAt ea.hom V z ≫ cellAt e.hom V z) ≫
        F(p,V).map (cellAt e.inv V z) ≫ 𝟙 _
    have hi : cellAt e.hom V z ≫ cellAt e.inv V z = 𝟙 _ :=
      congrArg (fun f => cellAt f V z) e.hom_inv_id
    simp only [Functor.map_comp, Category.assoc, Category.comp_id] at ht ⊢
    erw [← (F(p,V)).map_comp (cellAt ea.hom V z ≫ cellAt e.hom V z) (cellAt e.inv V z), Category.assoc,hi,Category.comp_id]
    erw [Category.id_comp,Category.comp_id] at ht
    exact ht
  obtain ⟨r,hr,hr'⟩ := bigJFixed_normalized_lift p pr act u j y ep (ea ≪≫ e) _ _ _ l he w hw
  refine ⟨r,hr,?_⟩
  apply Iso.ext
  ext V z
  have hk := congrArg (fun i => cellAt i.hom V z) hr'
  change (cellAt b.inv V z ≫ 𝟙 _) ≫ cellAt l.hom V z =
    cellAt r.hom V z ≫ cellAt b.inv V z ≫ 𝟙 _ at hk
  change cellAt b.hom V z ≫ cellAt r.hom V z = cellAt l.hom V z ≫ cellAt b.hom V z
  have h₁ : cellAt b.hom V z ≫ cellAt b.inv V z = 𝟙 _ :=
    congrArg (fun f => cellAt f V z) b.hom_inv_id
  have h₂ : cellAt b.inv V z ≫ cellAt b.hom V z = 𝟙 _ :=
    congrArg (fun f => cellAt f V z) b.inv_hom_id
  erw [Category.comp_id] at hk
  erw [← Category.comp_id (cellAt r.hom V z),← h₂,← Category.assoc (cellAt r.hom V z),
    ← hk,← Category.assoc,← Category.assoc,h₁,Category.id_comp]

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "U(" T ")" => twoFibreProductStack (PrestableTheory.p T) (PrestableTheory.q T)

open CategoryTheory.Bicategory MonoidalCategory
local notation "pr[" G "," Z "]" => groupSchemeActionProjectionPseudofunctor G Z
local notation "GP(" G "," Z ")" => (groupSchemeActionProduct G Z).X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- Transport a normalized family across a comparison of stable maps. -/
theorem bigJFixed_family_cell {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    {Q : StackOver (Spec (.of ℂ))} {W : StackInGroupoids.{0}}
    (l : St W ⟶ St Q.X) (w : St Q.X ⟶ St W)
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (t : St W ⟶ St (schemeStack L.left))
    (g : StackOver.Hom Q M(Y,k,β)) (T : PrestableTheory Y k β)
    (P : ((l ≫ g.left) ≫ T.p ≅ (l ≫ g.left) ≫ T.p) → Prop)

    (h : bigJFixed_family_loops l w aY t g T P)
    (x : StackOver.Hom Q M(Y,k,β)) (e : Cell(Q.X,M(Y,k,β).X;x.left,g.left)) :
    ∃ R, bigJFixed_family_loops l w aY t x T R ∧
      ∀ v, R v → ∃ v', P v' ∧
        whiskerRightIso (whiskerLeftIso l e) T.p ≪≫ v' =
          v ≪≫ whiskerRightIso (whiskerLeftIso l e) T.p := by
  obtain ⟨Z,hz,bY,δ,ha,p',ψ,act,hi,K,mF,j,ep,hg,hh⟩ := (bigJFixed_family_loops_iff ..).mp h
  let u := whiskerLeftIso pr[Z,M(Y,k,β)] ψ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(Z,M(Y,k,β))) (G := St T.B)) _ _ hi.symm ≪≫ whiskerLeftIso act.smul ψ.symm
  let b := whiskerLeftIso l e
  let R := fun v => ∃ ea, bigJFixed_normalized_loop T.p pr[Z,M(Y,k,β)] act.smul u j
    (l ≫ x.left) (ep ≪≫ b.symm) ea w v
  refine ⟨R,(bigJFixed_family_loops_iff ..).mpr ⟨Z,hz,bY,δ,ha,p',ψ,act,hi,K,mF,j,
    ep ≪≫ b.symm,hg,fun _ => Iff.rfl⟩,?_⟩
  rintro v ⟨ea,hv⟩
  obtain ⟨r,hr,he⟩ := bigJFixed_normalized_cell T.p _ _ u j b ep ea w v hv
  exact ⟨r,(hh r).mpr ⟨_,hr⟩,he⟩

/-- A comparison intertwining loops over a family intertwines the loops at a section. -/
theorem bigJFixed_section_natural {Q W M B : SchPseudofunctor.{0}}
    {l : W ⟶ Q} {s : Q ⟶ W} (us : s ≫ l ≅ 𝟙 Q)
    {x y : Q ⟶ M} (e : x ≅ y) (p : M ⟶ B)
    (v : (l ≫ x) ≫ p ≅ (l ≫ x) ≫ p) (r : (l ≫ y) ≫ p ≅ (l ≫ y) ≫ p)
    (h : whiskerRightIso (whiskerLeftIso l e) p ≪≫ r =
          v ≪≫ whiskerRightIso (whiskerLeftIso l e) p) :
    whiskerRightIso e p ≪≫ bigJFixed_section_loop us (y ≫ p)
      ((α_ l y p).symm ≪≫ r ≪≫ α_ l y p) =
      bigJFixed_section_loop us (x ≫ p) ((α_ l x p).symm ≪≫ v ≪≫ α_ l x p) ≪≫
        whiskerRightIso e p := by
  let b := whiskerRightIso e p
  let v₁ := (α_ l x p).symm ≪≫ v ≪≫ α_ l x p
  let r₁ := (α_ l y p).symm ≪≫ r ≪≫ α_ l y p
  have h₁ : whiskerLeftIso l b ≪≫ r₁ = v₁ ≪≫ whiskerLeftIso l b := by
    apply Iso.ext
    ext V z
    have ht := congrArg (fun i => cellAt i.hom V z) h
    change cellAt (whiskerLeftIso l b).hom V z ≫ (𝟙 _ ≫ cellAt r.hom V z ≫ 𝟙 _) =
      (𝟙 _ ≫ cellAt v.hom V z ≫ 𝟙 _) ≫ cellAt (whiskerLeftIso l b).hom V z
    erw [Category.comp_id,Category.id_comp,Category.comp_id,Category.id_comp]
    exact ht
  let d (q : Q ⟶ B) := (α_ s l q).symm ≪≫ whiskerRightIso us q ≪≫ (λ_ q)
  have hd : d (x ≫ p) ≪≫ b = whiskerLeftIso s (whiskerLeftIso l b) ≪≫ d (y ≫ p) := by
    apply Iso.ext
    ext V z
    change (𝟙 _ ≫ F(x ≫ p,V).map (cellAt us.hom V z) ≫ 𝟙 _) ≫ cellAt b.hom V z =
      cellAt b.hom V (F(s ≫ l,V).obj z) ≫ (𝟙 _ ≫ F(y ≫ p,V).map (cellAt us.hom V z) ≫ 𝟙 _)
    erw [Category.comp_id,Category.id_comp,Category.comp_id,Category.id_comp]
    exact (b.hom.as.app V).toNatTrans.naturality (cellAt us.hom V z)
  have hv : d (x ≫ p) ≪≫ bigJFixed_section_loop us (x ≫ p) v₁ =
      whiskerLeftIso s v₁ ≪≫ d (x ≫ p) := by
    rw [bigJFixed_section_loop_eq]
    exact Iso.self_symm_id_assoc _ _
  have hr : d (y ≫ p) ≪≫ bigJFixed_section_loop us (y ≫ p) r₁ =
      whiskerLeftIso s r₁ ≪≫ d (y ≫ p) := by
    rw [bigJFixed_section_loop_eq]
    exact Iso.self_symm_id_assoc _ _
  have h₂ : whiskerLeftIso s (whiskerLeftIso l b) ≪≫ whiskerLeftIso s r₁ =
      whiskerLeftIso s v₁ ≪≫ whiskerLeftIso s (whiskerLeftIso l b) := by
    apply Iso.ext
    ext V z
    exact congrArg (fun i => cellAt i.hom V (F(s,V).obj z)) h₁
  change b ≪≫ bigJFixed_section_loop us (y ≫ p) r₁ =
    bigJFixed_section_loop us (x ≫ p) v₁ ≪≫ b
  apply Iso.ext
  apply (cancel_epi (d (x ≫ p)).hom).mp
  have bh := congrArg Iso.hom hd
  have vr := congrArg Iso.hom hv
  have rr := congrArg Iso.hom hr
  have hh := congrArg Iso.hom h₂
  simp only [Iso.trans_hom] at bh vr rr hh ⊢
  rw [← Category.assoc,bh,Category.assoc,rr,← Category.assoc,hh,Category.assoc,
    ← bh,← Category.assoc,← vr,Category.assoc]

/-- Section loops on isomorphic stable maps are related by the marked comparison. -/
theorem bigJFixed_section_rebase {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    {Q : StackOver (Spec (.of ℂ))} {W : StackInGroupoids.{0}}
    (l : St W ⟶ St Q.X) (w : St Q.X ⟶ St W)
    {s : St Q.X ⟶ St W} (us : s ≫ l ≅ 𝟙 (St Q.X))
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (t : St W ⟶ St (schemeStack L.left))
    (g : StackOver.Hom Q M(Y,k,β)) (T : PrestableTheory Y k β)
    (V : Cell(Q.X,T.B;g.left.vcomp T.p,g.left.vcomp T.p) → Prop)
    (h : bigJFixed_section_loops l w us aY t g T V)
    (x : StackOver.Hom Q M(Y,k,β)) (e : Cell(Q.X,M(Y,k,β).X;x.left,g.left)) :
    ∃ R : Cell(Q.X,T.B;x.left.vcomp T.p,x.left.vcomp T.p) → Prop, bigJFixed_section_loops l w us aY t x T R ∧
      ∀ v, R v → ∃ v', V v' ∧ whiskerRightIso (B := SchPseudofunctor.{0}) e T.p ≪≫ v' = v ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) e T.p := by
  obtain ⟨P,hP,hv⟩ := (bigJFixed_section_loops_iff ..).mp h
  obtain ⟨R,hr,hc⟩ := bigJFixed_family_cell l w aY t g T P hP x e
  refine ⟨_,(bigJFixed_section_loops_iff ..).mpr ⟨R,hr,fun _ => Iff.rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨r,hur,he⟩ := hc u hu
  exact ⟨_,(hv _).mpr ⟨r,hur,rfl⟩,bigJFixed_section_natural us e T.p u r he⟩

end HodgeAtoms.Stack
