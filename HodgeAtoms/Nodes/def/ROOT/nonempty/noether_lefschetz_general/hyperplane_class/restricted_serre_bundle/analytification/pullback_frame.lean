module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Pulling back a local generator of a sheaf of modules
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

namespace HodgeAtoms

universe u

/-- Let `a : B → A` be continuous, `φ : S → a_* R` a morphism of sheaves of rings, `M` a sheaf of
`S`-modules and `σ ∈ M(U)` a section that freely generates `M` over every open of `U`. Then the
image of `σ` in `(φ^* M)(a⁻¹ U)` freely generates `φ^* M` over every open of `a⁻¹ U`. -/
@[blueprint "pullback_local_frame_bijective"]
theorem pullback_local_frame_bijective
    {A B : TopCat.{u}} (a : B ⟶ A)
    [(Opens.map a).IsContinuous (Opens.grothendieckTopology A) (Opens.grothendieckTopology B)]
    {S : Sheaf (Opens.grothendieckTopology A) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology B) RingCat.{u}}
    (φ : S ⟶ ((Opens.map a).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology A) (Opens.grothendieckTopology B)).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
    (M : SheafOfModules.{u} S) (U : Opens A) (σ : M.val.obj (op U))
    (hσ : ∀ (V : Opens A) (hV : V ≤ U), Function.Bijective
      (fun c : S.obj.obj (op V) => c • M.val.map (homOfLE hV).op σ))
    (V : Opens B) (hV : V ≤ (Opens.map a).obj U) :
    Function.Bijective (fun f : R.obj.obj (op V) =>
      f • ((SheafOfModules.pullback.{u} φ).obj M).val.map (homOfLE hV).op
        (show ((SheafOfModules.pullback.{u} φ).obj M).val.obj (op ((Opens.map a).obj U)) from
          ((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).unit.app M).val.app (op U) σ)) := by
  classical
  let adj := SheafOfModules.pullbackPushforwardAdjunction.{u} φ
  let L := (SheafOfModules.pullback.{u} φ).obj M
  let W : Opens B := (Opens.map a).obj U
  let η := adj.unit.app M
  let e : L.val.obj (op W) := η.val.app (op U) σ
  let adjW := SheafOfModules.overPushforwardOverAdj.{u} (R := R) W
  let N : SheafOfModules.{u} (R.over W) := SheafOfModules.unit _
  -- coordinates of a section of `M` in the frame `σ`
  let coordEquiv (P : Opens A) : S.obj.obj (op (U ⊓ P)) ≃ M.val.obj (op (U ⊓ P)) :=
    Equiv.ofBijective _ (hσ (U ⊓ P) inf_le_left)
  let coord (P : Opens A) (m : M.val.obj (op P)) : S.obj.obj (op (U ⊓ P)) :=
    (coordEquiv P).symm (M.val.map (homOfLE (inf_le_right : U ⊓ P ≤ P)).op m)
  have hcoord (P : Opens A) (m : M.val.obj (op P)) :
      coord P m • M.val.map (homOfLE (inf_le_left : U ⊓ P ≤ U)).op σ =
        M.val.map (homOfLE (inf_le_right : U ⊓ P ≤ P)).op m :=
    (coordEquiv P).apply_symm_apply _
  have hMres {P Q T : (Opens A)ᵒᵖ} (f : P ⟶ Q) (g : Q ⟶ T) (h : P ⟶ T) (x : M.val.obj P) :
      M.val.map g (M.val.map f x) = M.val.map h x := by
    rw [← M.val.map_comp_apply]
    exact M.val.congr_map_apply (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) x
  have hRres {P Q T : (Opens B)ᵒᵖ} (f : P ⟶ Q) (g : Q ⟶ T) (h : P ⟶ T) (x : R.obj.obj P) :
      R.obj.map g (R.obj.map f x) = R.obj.map h x := by
    rw [← ConcreteCategory.comp_apply, ← R.obj.map_comp,
      show f ≫ g = h from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  have hinj (P : Opens A) := (hσ (U ⊓ P) inf_le_left).1
  have coord_add (P : Opens A) (m₁ m₂ : M.val.obj (op P)) :
      coord P (m₁ + m₂) = coord P m₁ + coord P m₂ := by
    apply hinj P
    change coord P (m₁ + m₂) • _ = (coord P m₁ + coord P m₂) • _
    rw [hcoord, add_smul, hcoord, hcoord, map_add]
    rfl
  have coord_smul (P : Opens A) (r : S.obj.obj (op P)) (m : M.val.obj (op P)) :
      coord P (r • m) =
        S.obj.map (homOfLE (inf_le_right : U ⊓ P ≤ P)).op r * coord P m := by
    apply hinj P
    change coord P (r • m) • _ = (_ * coord P m) • _
    rw [hcoord, mul_smul, hcoord, M.val.map_smul]
    rfl
  have coord_res {P Q : Opens A} (h : Q ≤ P) (m : M.val.obj (op P)) :
      coord Q (M.val.map (homOfLE h).op m) =
        S.obj.map (homOfLE (inf_le_inf_left U h)).op (coord P m) := by
    apply hinj Q
    refine (hcoord Q (M.val.map (homOfLE h).op m)).trans ?_
    refine (hMres (homOfLE h).op (homOfLE (inf_le_right : U ⊓ Q ≤ Q)).op
      (homOfLE (inf_le_right.trans h : U ⊓ Q ≤ P)).op m).trans ?_
    refine (hMres (homOfLE (inf_le_right : U ⊓ P ≤ P)).op
      (homOfLE (inf_le_inf_left U h)).op
      (homOfLE (inf_le_right.trans h : U ⊓ Q ≤ P)).op m).symm.trans ?_
    refine (congrArg (M.val.map (homOfLE (inf_le_inf_left U h)).op) (hcoord P m).symm).trans ?_
    refine (M.val.map_smul _ _ _).trans ?_
    exact congrArg (fun y => S.obj.map (homOfLE (inf_le_inf_left U h)).op (coord P m) • y)
      (hMres (homOfLE (inf_le_left : U ⊓ P ≤ U)).op (homOfLE (inf_le_inf_left U h)).op
        (homOfLE (inf_le_left : U ⊓ Q ≤ U)).op σ)
  have hstar (P : Opens A) :
      ((Over.star W).obj ((Opens.map a).obj P)).left ≤ (Opens.map a).obj (U ⊓ P) := by
    have h1 : (W ⨯ (Opens.map a).obj P) ≤ W := leOfHom prod.fst
    have h2 : (W ⨯ (Opens.map a).obj P) ≤ (Opens.map a).obj P := leOfHom prod.snd
    exact fun x hx => ⟨h1 hx, h2 hx⟩
  let φr (Q : Opens A) : S.obj.obj (op Q) →+* R.obj.obj (op ((Opens.map a).obj Q)) :=
    (φ.hom.app (op Q)).hom
  let ρ {P Q : Opens B} (h : Q ≤ P) : R.obj.obj (op P) →+* R.obj.obj (op Q) :=
    (R.obj.map (homOfLE h).op).hom
  have hρρ {P Q T : Opens B} (h₁ : Q ≤ P) (h₂ : T ≤ Q) (h₃ : T ≤ P) (x : R.obj.obj (op P)) :
      ρ h₂ (ρ h₁ x) = ρ h₃ x :=
    hRres (homOfLE h₁).op (homOfLE h₂).op (homOfLE h₃).op x
  have hφnat {P Q : Opens A} (h : Q ≤ P) (x : S.obj.obj (op P)) :
      φr Q (S.obj.map (homOfLE h).op x) = ρ ((Opens.map a).monotone h) (φr P x) :=
    congr($(φ.hom.naturality (homOfLE h).op) x)
  let tf (P : Opens A) (m : M.val.obj (op P)) :
      R.obj.obj (op ((Over.star W).obj ((Opens.map a).obj P)).left) :=
    ρ (hstar P) (φr (U ⊓ P) (coord P m))
  have tf_add (P : Opens A) (m₁ m₂ : M.val.obj (op P)) :
      tf P (m₁ + m₂) = tf P m₁ + tf P m₂ := by
    change ρ (hstar P) (φr (U ⊓ P) (coord P (m₁ + m₂))) = _
    rw [coord_add, map_add, map_add]
  have hsnd (P : Opens A) :
      ((Over.star W).obj ((Opens.map a).obj P)).left ≤ (Opens.map a).obj P :=
    leOfHom (prod.snd : W ⨯ (Opens.map a).obj P ⟶ _)
  have tf_smul (P : Opens A) (r : S.obj.obj (op P)) (m : M.val.obj (op P)) :
      tf P (r • m) = ρ (hsnd P) (φr P r) * tf P m := by
    change ρ (hstar P) (φr (U ⊓ P) (coord P (r • m))) = _
    rw [coord_smul, map_mul, map_mul, hφnat, hρρ]
  have hstarmono {P Q : Opens A} (h : Q ≤ P) :
      ((Over.star W).obj ((Opens.map a).obj Q)).left ≤
        ((Over.star W).obj ((Opens.map a).obj P)).left :=
    leOfHom (prod.map (𝟙 W) (homOfLE ((Opens.map a).monotone h)))
  have tf_res {P Q : Opens A} (h : Q ≤ P) (m : M.val.obj (op P)) :
      tf Q (M.val.map (homOfLE h).op m) = ρ (hstarmono h) (tf P m) := by
    change ρ (hstar Q) (φr (U ⊓ Q) (coord Q _)) = ρ (hstarmono h) (ρ (hstar P) _)
    rw [coord_res, hφnat, hρρ _ _ ((hstarmono h).trans (hstar P)), hρρ]
  let T : SheafOfModules.{u} S := (SheafOfModules.pushforward.{u} φ).obj
      ((SheafOfModules.pushforward.{u} (SheafOfModules.pushforwardOver W)).obj N)
  let t : M ⟶ T := by
    refine ⟨⟨fun P => ModuleCat.ofHom (X := M.val.obj P) (Y := T.val.obj P)
      { toFun := tf P.unop, map_add' := tf_add P.unop, map_smul' := ?_ }, ?_⟩⟩
    · intro r m
      exact tf_smul P.unop r m
    · intro P Q f
      ext m
      exact tf_res (leOfHom f.unop) m
  let ψ : L ⟶ (SheafOfModules.pushforward.{u} (SheafOfModules.pushforwardOver W)).obj N :=
    (adj.homEquiv _ _).symm t
  let Lo : SheafOfModules.{u} (R.over W) := (SheafOfModules.pushforward.{u} (𝟙 (R.over W))).obj L
  let v : Lo ⟶ N := (adjW.homEquiv _ _).symm ψ
  have hLres {P Q T : (Opens B)ᵒᵖ} (f : P ⟶ Q) (g : Q ⟶ T) (h : P ⟶ T) (x : L.val.obj P) :
      L.val.map g (L.val.map f x) = L.val.map h x := by
    rw [← L.val.map_comp_apply]
    exact L.val.congr_map_apply (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) x
  let ηa (P : Opens A) (x : M.val.obj (op P)) : L.val.obj (op ((Opens.map a).obj P)) :=
    η.val.app (op P) x
  have hη {P Q : Opens A} (h : Q ≤ P) (x : M.val.obj (op P)) :
      ηa Q (M.val.map (homOfLE h).op x) =
        L.val.map (homOfLE ((Opens.map a).monotone h)).op (ηa P x) :=
    PresheafOfModules.naturality_apply η.val (homOfLE h).op x
  have hηsmul (Q : Opens A) (c : S.obj.obj (op Q)) (x : M.val.obj (op Q)) :
      ηa Q (c • x) = φr Q c • ηa Q x :=
    (η.val.app (op Q)).hom.map_smul c x
  have hfst (P : Opens A) : ((Over.star W).obj ((Opens.map a).obj P)).left ≤ W :=
    leOfHom (prod.fst : W ⨯ (Opens.map a).obj P ⟶ _)
  have hI (P : Opens A) (m : M.val.obj (op P)) :
      φr (U ⊓ P) (coord P m) •
          L.val.map (homOfLE ((Opens.map a).monotone (inf_le_left : U ⊓ P ≤ U))).op e =
        L.val.map (homOfLE ((Opens.map a).monotone (inf_le_right : U ⊓ P ≤ P))).op (ηa P m) := by
    have h1 := congrArg (fun y => φr (U ⊓ P) (coord P m) • y)
      (hη (inf_le_left : U ⊓ P ≤ U) σ).symm
    have h2 := (hηsmul (U ⊓ P) (coord P m) (M.val.map (homOfLE inf_le_left).op σ)).symm
    have h3 := congrArg (ηa (U ⊓ P)) (hcoord P m)
    have h4 := hη (inf_le_right : U ⊓ P ≤ P) m
    exact h1.trans (h2.trans (h3.trans h4))
  have hkey (P : Opens A) (m : M.val.obj (op P)) :
      tf P m • L.val.map (homOfLE (hfst P)).op e =
        L.val.map (homOfLE (hsnd P)).op (ηa P m) := by
    have h1 : tf P m • L.val.map (homOfLE (hfst P)).op e =
        ρ (hstar P) (φr (U ⊓ P) (coord P m)) • L.val.map (homOfLE (hstar P)).op
          (L.val.map (homOfLE ((Opens.map a).monotone (inf_le_left : U ⊓ P ≤ U))).op e) :=
      congrArg (fun y => tf P m • y)
        (hLres (homOfLE ((Opens.map a).monotone (inf_le_left : U ⊓ P ≤ U))).op
          (homOfLE (hstar P)).op (homOfLE (hfst P)).op e).symm
    have h2 := (L.val.map_smul (homOfLE (hstar P)).op (φr (U ⊓ P) (coord P m))
      (L.val.map (homOfLE ((Opens.map a).monotone (inf_le_left : U ⊓ P ≤ U))).op e)).symm
    have h3 := congrArg (fun y => L.val.map (homOfLE (hstar P)).op y) (hI P m)
    have h4 := hLres (homOfLE ((Opens.map a).monotone (inf_le_right : U ⊓ P ≤ P))).op
      (homOfLE (hstar P)).op (homOfLE (hsnd P)).op (ηa P m)
    exact h1.trans (h2.trans (h3.trans h4))
  have hψ : adjW.unit.app L ≫ (SheafOfModules.pushforward.{u}
      (SheafOfModules.pushforwardOver W)).map v = ψ := by
    have h := (adjW.homEquiv L N).apply_symm_apply ψ
    rwa [Adjunction.homEquiv_unit] at h
  have ht : adj.unit.app M ≫ (SheafOfModules.pushforward.{u} φ).map ψ = t := by
    have h := (adj.homEquiv M _).apply_symm_apply t
    rwa [Adjunction.homEquiv_unit] at h
  have hψapp (X : Opens B) (x : L.val.obj (op X)) :
      ψ.val.app (op X) x = v.val.app (op ((Over.star W).obj X))
        (L.val.map (homOfLE (leOfHom (prod.snd : W ⨯ X ⟶ X))).op x) := by
    rw [← hψ]
    exact congrArg (v.val.app (op ((Over.star W).obj X)))
      (L.val.congr_map_apply (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) x)
  have hvstar (P : Opens A) (m : M.val.obj (op P)) :
      v.val.app (op ((Over.star W).obj ((Opens.map a).obj P)))
        (L.val.map (homOfLE (hsnd P)).op (ηa P m)) = tf P m := by
    have h : ψ.val.app (op ((Opens.map a).obj P)) (ηa P m) = tf P m :=
      congr($(ht).val.app (op P) m)
    rw [hψapp] at h
    exact h
  have hcoordσ : coord U σ = 1 := by
    apply hinj U
    refine (hcoord U σ).trans ?_
    exact (one_smul _ _).symm
  have htfσ : tf U σ = 1 := by
    change ρ (hstar U) (φr (U ⊓ U) (coord U σ)) = 1
    rw [hcoordσ, map_one, map_one]
  have hleT (T : Over W) : T.left ≤ W := leOfHom T.hom
  let uf (T : Over W) (f : R.obj.obj (op T.left)) : L.val.obj (op T.left) :=
    f • L.val.map (homOfLE (hleT T)).op e
  let u : N ⟶ Lo := by
    refine ⟨⟨fun T => ModuleCat.ofHom (X := N.val.obj T) (Y := Lo.val.obj T)
      { toFun := uf T.unop, map_add' := ?_, map_smul' := ?_ }, ?_⟩⟩
    · intro f g
      exact add_smul (M := L.val.obj (op T.unop.left))
        (show R.obj.obj (op T.unop.left) from f) (show R.obj.obj (op T.unop.left) from g)
        (L.val.map (homOfLE (hleT T.unop)).op e)
    · intro r f
      exact mul_smul (show R.obj.obj (op T.unop.left) from r)
        (show R.obj.obj (op T.unop.left) from f)
        (L.val.map (homOfLE (hleT T.unop)).op e : L.val.obj (op T.unop.left))
    · intro T T' g
      refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
      have h := L.val.map_smul (g.unop.left).op f (L.val.map (homOfLE (hleT T.unop)).op e)
      exact (congrArg (fun y => R.obj.map (g.unop.left).op f • y)
        (hLres (homOfLE (hleT T.unop)).op (g.unop.left).op
          (homOfLE (hleT T'.unop)).op e).symm).trans h.symm
  have hvu : v ≫ u = 𝟙 Lo := by
    apply (adjW.homEquiv L Lo).injective
    apply (adj.homEquiv M _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      Adjunction.homEquiv_unit]
    refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun P => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    exact (congrArg (uf _) (hvstar P.unop m)).trans (hkey P.unop m)
  let T0 : Over W := Over.mk (homOfLE hV)
  have hstarU : V ≤ ((Over.star W).obj ((Opens.map a).obj U)).left :=
    leOfHom (prod.lift (homOfLE hV) (homOfLE hV) : V ⟶ W ⨯ (Opens.map a).obj U)
  let g0 : T0 ⟶ (Over.star W).obj ((Opens.map a).obj U) :=
    Over.homMk (homOfLE hstarU) (Subsingleton.elim _ _)
  have hv1 : @Eq (R.obj.obj (op V)) (v.val.app (op T0) (L.val.map (homOfLE hV).op e)) 1 := by
    have hnat := PresheafOfModules.naturality_apply v.val g0.op
      (L.val.map (homOfLE (hsnd U)).op (ηa U σ))
    have hL : Lo.val.map g0.op (L.val.map (homOfLE (hsnd U)).op (ηa U σ)) =
        L.val.map (homOfLE hV).op e :=
      hLres _ _ _ _
    refine (congrArg (v.val.app (op T0)) hL.symm).trans (hnat.trans ?_)
    refine (congrArg (N.val.map g0.op) ((hvstar U σ).trans htfσ)).trans ?_
    exact map_one (R.obj.map (homOfLE hstarU).op).hom
  have hlin (f : R.obj.obj (op V)) :
      @Eq (R.obj.obj (op V)) (v.val.app (op T0) (f • L.val.map (homOfLE hV).op e)) f := by
    refine ((v.val.app (op T0)).hom.map_smul f _).trans ?_
    refine (congrArg (fun y : R.obj.obj (op V) => f * y) hv1).trans ?_
    exact mul_one f
  change Function.Bijective (fun f : R.obj.obj (op V) => f • L.val.map (homOfLE hV).op e)
  constructor
  · intro f₁ f₂ hf
    have h := congrArg (v.val.app (op T0)) hf
    exact (hlin f₁).symm.trans (h.trans (hlin f₂))
  · intro l
    exact ⟨v.val.app (op T0) l, congr($(hvu).val.app (op T0) l)⟩

end HodgeAtoms
