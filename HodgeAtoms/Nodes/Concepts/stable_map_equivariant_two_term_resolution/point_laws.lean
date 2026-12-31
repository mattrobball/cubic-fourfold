module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps

public noncomputable section
open CategoryTheory AlgebraicGeometry Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

/-- Rewriting a pullback cocycle in terms of the pointwise maps with matched target and source gives their composition law on the universal triple. -/
theorem framePointTransportFaces {P X W : Scheme} (A Q : P ⟶ X) (E : X.Modules)
    (φ : (pullback A).obj E ≅ (pullback Q).obj E)
    (M B R : W ⟶ P) (ma : M ≫ A = B ≫ A) (bq : B ≫ Q = R ≫ A) (mq : M ≫ Q = R ≫ Q)
    (L : ∀ {U : Scheme} (t : U ⟶ P) (x y : U ⟶ X), t ≫ A = x → t ≫ Q = y →
        ((pullback x).obj E ≅ (pullback y).obj E))
    (spec : ∀ {U : Scheme} (t : U ⟶ P) (x y : U ⟶ X) (hx : t ≫ A = x) (hy : t ≫ Q = y),
        (L t x y hx hy).hom = (pullbackCongr hx.symm).hom.app E ≫
          (pullbackComp t A).inv.app E ≫ (pullback t).map φ.hom ≫
          (pullbackComp t Q).hom.app E ≫ (pullbackCongr hy).hom.app E)
    (hc : (pullbackComp M A).inv.app E ≫ (pullback M).map φ.hom ≫
      (pullbackComp M Q).hom.app E ≫ (pullbackCongr mq).hom.app E =
      (pullbackCongr ma).hom.app E ≫ (pullbackComp B A).inv.app E ≫
      (pullback B).map φ.hom ≫ (pullbackComp B Q).hom.app E ≫
      (pullbackCongr bq).hom.app E ≫ (pullbackComp R A).inv.app E ≫
      (pullback R).map φ.hom ≫ (pullbackComp R Q).hom.app E) :
    (L M _ _ ma mq).hom = (L B _ _ rfl bq).hom ≫ (L R _ _ rfl rfl).hom := by
  rw [spec, spec, spec, hc]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app, NatTrans.id_app, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- For a group action with parametrized pairs and triples, a natural transport satisfying the three-face equality acts on the fibres at every test scheme, compatibly with change of test scheme, multiplication and the unit. -/
theorem framePointTransportAction {S : Scheme} {G Y : Over S} [GrpObj G] [ModObj G Y]
    {P W : Scheme} (A Q : P ⟶ Y.left) (E : Y.left.Modules)
    (M B R : W ⟶ P) (ma : M ≫ A = B ≫ A) (bq : B ≫ Q = R ≫ A) (mq : M ≫ Q = R ≫ Q)
    (L : ∀ {U : Scheme} (t : U ⟶ P) (x y : U ⟶ Y.left), t ≫ A = x → t ≫ Q = y →
        ((pullback x).obj E ≅ (pullback y).obj E))
    (nat : ∀ {U V : Scheme} (k : V ⟶ U) (t : U ⟶ P) (x y : U ⟶ Y.left)
        (hx : t ≫ A = x) (hy : t ≫ Q = y)
        (t' : V ⟶ P) (_ht : t' = k ≫ t)
        (x' y' : V ⟶ Y.left) (hx' : t' ≫ A = x') (hy' : t' ≫ Q = y')
        (ex : k ≫ x = x') (ey : k ≫ y = y'),
        (L t' x' y' hx' hy').hom = (pullbackCongr ex.symm).hom.app E ≫
          (pullbackComp k x).inv.app E ≫ (pullback k).map (L t x y hx hy).hom ≫
          (pullbackComp k y).hom.app E ≫ (pullbackCongr ey).hom.app E)
    (law : (L M _ _ ma mq).hom = (L B _ _ rfl bq).hom ≫ (L R _ _ rfl rfl).hom)
    (J : ∀ {U : Over S}, (U ⟶ G) → (U ⟶ Y) → (U.left ⟶ P))
    (K : ∀ {U : Over S}, (U ⟶ G) → (U ⟶ G) → (U ⟶ Y) → (U.left ⟶ W))
    (ha : ∀ {U : Over S} (g : U ⟶ G) (x y : U ⟶ Y), g • x = y → J g x ≫ A = y.left)
    (hq : ∀ {U : Over S} (g : U ⟶ G) (x : U ⟶ Y), J g x ≫ Q = x.left)
    (hm : ∀ {U : Over S} (g h : U ⟶ G) (x : U ⟶ Y), J (g * h) x = K g h x ≫ M)
    (hb : ∀ {U : Over S} (g h : U ⟶ G) (x y : U ⟶ Y), h • x = y → J g y = K g h x ≫ B)
    (hr : ∀ {U : Over S} (g h : U ⟶ G) (x : U ⟶ Y), J h x = K g h x ≫ R)
    (hj : ∀ {U V : Over S} (k : V ⟶ U) (g : U ⟶ G) (x : U ⟶ Y) (g' : V ⟶ G) (x' : V ⟶ Y),
      k ≫ g = g' → k ≫ x = x' → J g' x' = k.left ≫ J g x) :
    ∃ F : ∀ {U : Over S} (g : U ⟶ G) (x y : U ⟶ Y), g • x = y →
        ((pullback y.left).obj E ≅ (pullback x.left).obj E),
      (∀ {U V : Over S} (k : V ⟶ U) (g : U ⟶ G) (x y : U ⟶ Y)
        (h : g • x = y) (g' : V ⟶ G) (x' y' : V ⟶ Y) (h' : g' • x' = y')
        (_hg : k ≫ g = g') (ex : k.left ≫ x.left = x'.left) (ey : k.left ≫ y.left = y'.left),
        (F g' x' y' h').hom = (pullbackCongr ey.symm).hom.app E ≫
          (pullbackComp k.left y.left).inv.app E ≫ (pullback k.left).map (F g x y h).hom ≫
          (pullbackComp k.left x.left).hom.app E ≫ (pullbackCongr ex).hom.app E) ∧
      (∀ {U : Over S} (g h : U ⟶ G) (x y z : U ⟶ Y)
        (hx : h • x = y) (hy : g • y = z) (hz : (g * h) • x = z),
        (F (g * h) x z hz).hom = (F g y z hy).hom ≫ (F h x y hx).hom) ∧
      ∀ {U : Over S} (x : U ⟶ Y), (F 1 x x (one_smul _ x)).hom = 𝟙 _ := by
  let F {U : Over S} (g : U ⟶ G) (x y : U ⟶ Y) (h : g • x = y) :=
    L (J g x) y.left x.left (ha g x y h) (hq g x)
  have mul {U : Over S} (g h : U ⟶ G) (x y z : U ⟶ Y)
      (hx : h • x = y) (hy : g • y = z) (hz : (g * h) • x = z) :
      (F (g * h) x z hz).hom = (F g y z hy).hom ≫ (F h x y hx).hom := by
    exact framePointTransportMul A Q E M B R ma bq mq
      L nat law (K g h x) (J (g * h) x) (J g y) (J h x)
      (hm g h x) (hb g h x y hx) (hr g h x) z.left y.left x.left
      (ha _ _ _ hz) (hq _ _) (ha _ _ _ hy) (hq _ _) (ha _ _ _ hx) (hq _ _)
  refine ⟨@F, ?_, @mul, ?_⟩
  · intro U V k g x y h g' x' y' h' hg ex ey
    have hxx : k ≫ x = x' := Over.OverMorphism.ext ex
    have ht := hj k g x g' x' hg hxx
    exact nat k.left (J g x) _ _ (ha _ _ _ h) (hq _ _)
      (J g' x') ht _ _ (ha _ _ _ h') (hq _ _) ey ex
  · intro U x
    have hx : (1 : U ⟶ G) • x = x := one_smul _ _
    have he := mul 1 1 x x x hx hx (by rw [one_mul, hx])
    have aux (g : U ⟶ G) (hg : g = 1) (h : g • x = x) :
        (F g x x h).hom = (F 1 x x hx).hom := by subst g; rfl
    have hu : ((1 : U ⟶ G) * 1) • x = x := by rw [one_mul, hx]
    rw [aux _ (one_mul 1) hu] at he
    apply (cancel_epi (F 1 x x hx).hom).mp
    rw [Category.comp_id]
    exact he.symm

/-- A pullback isomorphism satisfying the cocycle on a diagram parametrizing the action and its three faces gives a functorial action on all test fibres. -/
theorem framePointTransportFamily {S : Scheme} {G Y : Over S} [GrpObj G] [ModObj G Y]
    {P W : Scheme} (A Q : P ⟶ Y.left) (E : Y.left.Modules)
    (φ : (pullback A).obj E ≅ (pullback Q).obj E)
    (M B R : W ⟶ P) (ma : M ≫ A = B ≫ A) (bq : B ≫ Q = R ≫ A) (mq : M ≫ Q = R ≫ Q)
    (hc : (pullbackComp M A).inv.app E ≫ (pullback M).map φ.hom ≫
      (pullbackComp M Q).hom.app E ≫ (pullbackCongr mq).hom.app E =
      (pullbackCongr ma).hom.app E ≫ (pullbackComp B A).inv.app E ≫
      (pullback B).map φ.hom ≫ (pullbackComp B Q).hom.app E ≫
      (pullbackCongr bq).hom.app E ≫ (pullbackComp R A).inv.app E ≫
      (pullback R).map φ.hom ≫ (pullbackComp R Q).hom.app E)
    (J : ∀ {U : Over S}, (U ⟶ G) → (U ⟶ Y) → (U.left ⟶ P))
    (K : ∀ {U : Over S}, (U ⟶ G) → (U ⟶ G) → (U ⟶ Y) → (U.left ⟶ W))
    (ha : ∀ {U : Over S} (g : U ⟶ G) (x y : U ⟶ Y), g • x = y → J g x ≫ A = y.left)
    (hq : ∀ {U : Over S} (g : U ⟶ G) (x : U ⟶ Y), J g x ≫ Q = x.left)
    (hm : ∀ {U : Over S} (g h : U ⟶ G) (x : U ⟶ Y), J (g * h) x = K g h x ≫ M)
    (hb : ∀ {U : Over S} (g h : U ⟶ G) (x y : U ⟶ Y), h • x = y → J g y = K g h x ≫ B)
    (hr : ∀ {U : Over S} (g h : U ⟶ G) (x : U ⟶ Y), J h x = K g h x ≫ R)
    (hj : ∀ {U V : Over S} (k : V ⟶ U) (g : U ⟶ G) (x : U ⟶ Y) (g' : V ⟶ G) (x' : V ⟶ Y),
      k ≫ g = g' → k ≫ x = x' → J g' x' = k.left ≫ J g x) :
    ∃ F : ∀ {U : Over S} (g : U ⟶ G) (x y : U ⟶ Y), g • x = y →
        ((pullback y.left).obj E ≅ (pullback x.left).obj E),
      (∀ {U V : Over S} (k : V ⟶ U) (g : U ⟶ G) (x y : U ⟶ Y)
        (h : g • x = y) (g' : V ⟶ G) (x' y' : V ⟶ Y) (h' : g' • x' = y')
        (_hg : k ≫ g = g') (ex : k.left ≫ x.left = x'.left) (ey : k.left ≫ y.left = y'.left),
        (F g' x' y' h').hom = (pullbackCongr ey.symm).hom.app E ≫
          (pullbackComp k.left y.left).inv.app E ≫ (pullback k.left).map (F g x y h).hom ≫
          (pullbackComp k.left x.left).hom.app E ≫ (pullbackCongr ex).hom.app E) ∧
      (∀ {U : Over S} (g h : U ⟶ G) (x y z : U ⟶ Y)
        (hx : h • x = y) (hy : g • y = z) (hz : (g * h) • x = z),
        (F (g * h) x z hz).hom = (F g y z hy).hom ≫ (F h x y hx).hom) ∧
      ∀ {U : Over S} (x : U ⟶ Y), (F 1 x x (one_smul _ x)).hom = 𝟙 _ := by
  obtain ⟨L,spec,nat⟩ := framePointTransport A Q E φ
  have law := framePointTransportFaces A Q E φ M B R ma bq mq L spec hc
  exact framePointTransportAction A Q E M B R ma bq mq L nat law J K ha hq hm hb hr hj

/-- On a group scheme acting on a scheme, the canonical pair and triple of points evaluate the action diagram, so the linearization cocycle gives the point laws. -/
theorem framePointTransportNative {S : Scheme} {G Y : Over S} [GrpObj G] [ModObj G Y]
    (A Q : (G ⊗ Y).left ⟶ Y.left) (E : Y.left.Modules)
    (φ : (pullback A).obj E ≅ (pullback Q).obj E)
    (M B R : ((G ⊗ G) ⊗ Y).left ⟶ (G ⊗ Y).left)
    (eA : A = (ModObj.smul (M := G) (X := Y)).left) (eQ : Q = (snd G Y).left)
    (eM : M = (μ[G] ▷ Y).left)
    (eB : B = ((α_ G G Y).hom ≫ (G ◁ ModObj.smul (M := G) (X := Y))).left)
    (eR : R = ((α_ G G Y).hom ≫ snd G (G ⊗ Y)).left)
    (ma : M ≫ A = B ≫ A) (bq : B ≫ Q = R ≫ A) (mq : M ≫ Q = R ≫ Q)
    (hc : (pullbackComp M A).inv.app E ≫ (pullback M).map φ.hom ≫
      (pullbackComp M Q).hom.app E ≫ (pullbackCongr mq).hom.app E =
      (pullbackCongr ma).hom.app E ≫ (pullbackComp B A).inv.app E ≫
      (pullback B).map φ.hom ≫ (pullbackComp B Q).hom.app E ≫
      (pullbackCongr bq).hom.app E ≫ (pullbackComp R A).inv.app E ≫
      (pullback R).map φ.hom ≫ (pullbackComp R Q).hom.app E) :
    ∃ F : ∀ {U : Over S} (g : U ⟶ G) (x y : U ⟶ Y), g • x = y →
        ((pullback y.left).obj E ≅ (pullback x.left).obj E),
      (∀ {U V : Over S} (k : V ⟶ U) (g : U ⟶ G) (x y : U ⟶ Y)
        (h : g • x = y) (g' : V ⟶ G) (x' y' : V ⟶ Y) (h' : g' • x' = y')
        (_hg : k ≫ g = g') (ex : k.left ≫ x.left = x'.left) (ey : k.left ≫ y.left = y'.left),
        (F g' x' y' h').hom = (pullbackCongr ey.symm).hom.app E ≫
          (pullbackComp k.left y.left).inv.app E ≫ (pullback k.left).map (F g x y h).hom ≫
          (pullbackComp k.left x.left).hom.app E ≫ (pullbackCongr ex).hom.app E) ∧
      (∀ {U : Over S} (g h : U ⟶ G) (x y z : U ⟶ Y)
        (hx : h • x = y) (hy : g • y = z) (hz : (g * h) • x = z),
        (F (g * h) x z hz).hom = (F g y z hy).hom ≫ (F h x y hx).hom) ∧
      ∀ {U : Over S} (x : U ⟶ Y), (F 1 x x (one_smul _ x)).hom = 𝟙 _ := by
  have ha {U : Over S} (g : U ⟶ G) (x y : U ⟶ Y) (h : g • x = y) :
      (lift g x).left ≫ A = y.left := by
    rw [eA]
    exact congrArg (fun f : U ⟶ Y => f.left) h
  have hq {U : Over S} (g : U ⟶ G) (x : U ⟶ Y) :
      (lift g x).left ≫ Q = x.left := by
    rw [eQ]
    exact congrArg (fun f : U ⟶ Y => f.left) (lift_snd g x)
  refine framePointTransportFamily (G := G) (Y := Y) A Q E φ M B R
    ma bq mq hc (fun g x => (lift g x).left) (fun g h x => (lift (lift g h) x).left)
    ha hq ?_ ?_ ?_ ?_
  · intro U g h x
    rw [eM]
    exact congrArg (fun f : U ⟶ (G ⊗ Y) => f.left)
      (show lift (g * h) x = lift (lift g h) x ≫ (μ[G] ▷ Y) by simp [Hom.mul_def])
  · intro U g h x y hx
    rw [eB]
    exact congrArg (fun f : U ⟶ (G ⊗ Y) => f.left)
      (show lift g y = lift (lift g h) x ≫ ((α_ G G Y).hom ≫ (G ◁ ModObj.smul (M := G) (X := Y))) by rw [← hx]; simp [Hom.smul_def])
  · intro U g h x
    rw [eR]
    exact congrArg (fun f : U ⟶ (G ⊗ Y) => f.left)
      (show lift h x = lift (lift g h) x ≫ ((α_ G G Y).hom ≫ snd G (G ⊗ Y)) by simp)
  · intro U V k g x g' x' hg hx
    exact congrArg (fun f : V ⟶ (G ⊗ Y) => f.left)
      (show lift g' x' = k ≫ lift g x by rw [comp_lift, hg, hx])

/-- A coherent linearization yields identifications of fibres over translated scheme points, natural under arbitrary base change and multiplicative in the group element. The identification for the identity element is the identity. -/
theorem frameLinearizationPoint {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {E : X.Modules} (lin : CoherentLinearizationGeneral (G := G) p E) :
    ∃ F : ∀ {U : Over S} (g : U ⟶ G) (x y : U ⟶ Over.mk p), g • x = y →
        ((pullback y.left).obj E ≅ (pullback x.left).obj E),
      (∀ {U V : Over S} (k : V ⟶ U) (g : U ⟶ G) (x y : U ⟶ Over.mk p)
        (h : g • x = y) (g' : V ⟶ G) (x' y' : V ⟶ Over.mk p) (h' : g' • x' = y')
        (_hg : k ≫ g = g') (ex : k.left ≫ x.left = x'.left) (ey : k.left ≫ y.left = y'.left),
        (F g' x' y' h').hom = (pullbackCongr ey.symm).hom.app E ≫
          (pullbackComp k.left y.left).inv.app E ≫ (pullback k.left).map (F g x y h).hom ≫
          (pullbackComp k.left x.left).hom.app E ≫ (pullbackCongr ex).hom.app E) ∧
      (∀ {U : Over S} (g h : U ⟶ G) (x y z : U ⟶ Over.mk p)
        (hx : h • x = y) (hy : g • y = z) (hz : (g * h) • x = z),
        (F (g * h) x z hz).hom = (F g y z hy).hom ≫ (F h x y hx).hom) ∧
      ∀ {U : Over S} (x : U ⟶ Over.mk p), (F 1 x x (one_smul _ x)).hom = 𝟙 _ := by
  let Y := Over.mk p
  let A : G ⊗ Y ⟶ Y := ModObj.smul (M := G) (X := Y)
  let Q := snd G Y
  let M := μ[G] ▷ Y
  let B := (α_ G G Y).hom ≫ (G ◁ A)
  let R := (α_ G G Y).hom ≫ snd G (G ⊗ Y)
  let u := (λ_ Y).inv ≫ (η[G] ▷ Y)
  obtain ⟨a₀,eA⟩ : ∃ t, t = A.left := ⟨_, rfl⟩
  obtain ⟨q₀,eQ⟩ : ∃ t, t = Q.left := ⟨_, rfl⟩
  obtain ⟨m₀,eM⟩ : ∃ t, t = M.left := ⟨_, rfl⟩
  obtain ⟨b₀,eB⟩ : ∃ t, t = B.left := ⟨_, rfl⟩
  obtain ⟨r₀,eR⟩ : ∃ t, t = R.left := ⟨_, rfl⟩
  obtain ⟨u₀,eu⟩ : ∃ t, t = u.left := ⟨_, rfl⟩
  have ma : m₀ ≫ a₀ = b₀ ≫ a₀ := by
    rw [eM, eA, eB]
    change (M ≫ A).left = (B ≫ A).left
    simp only [A, M, B, ModObj.mul_smul_self, Category.assoc]
  have bq : b₀ ≫ q₀ = r₀ ≫ a₀ := by
    rw [eB, eQ, eR, eA]
    change (B ≫ Q).left = (R ≫ A).left
    simp only [B, Q, R, Category.assoc, whiskerLeft_snd]
  have mq : m₀ ≫ q₀ = r₀ ≫ q₀ := by
    rw [eM, eQ, eR]
    change (M ≫ Q).left = (R ≫ Q).left
    simp only [M, Q, R, Category.assoc, whiskerRight_snd, associator_hom_snd_snd]
  have ua : u₀ ≫ a₀ = 𝟙 X := by
    rw [eu, eA]
    change (u ≫ A).left = 𝟙 X
    rw [show u ≫ A = 𝟙 Y by unfold u A; rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]]
    rfl
  have uq : u₀ ≫ q₀ = 𝟙 X := by
    rw [eu, eQ]
    change (u ≫ Q).left = 𝟙 X
    rw [show u ≫ Q = 𝟙 Y by unfold u Q; rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]]
    rfl
  obtain ⟨φ,_,_,hc⟩ := CoherentLinearizationGeneral.laws_of_eq (G := G) p
    (a := a₀) (q := q₀) (u := u₀) (m := m₀) (b := b₀) (r := r₀)
    eA eQ eu eM eB eR ua uq ma bq mq lin
  exact framePointTransportNative (G := G) (Y := Y) a₀ q₀ E φ m₀ b₀ r₀
    eA eQ eM eB eR ma bq mq hc

end HodgeAtoms
